import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Nat.Log

/-!
# Is there a randomized VOLUME complexity strictly between log-star and log?

Source: https://jukkasuomela.fi/open/ (VOLUME model, LCL complexities)
Definitions: https://arxiv.org/abs/1907.08160, Sections 2.1–2.5
Credit: @huynd2210
-/

namespace OMA.S_e_volume_randomized_gap

/-- Lists in port order, with zero-based ports. -/
abbrev Graph (n : ℕ) := Fin n → List (Fin n)

def bounded {n : ℕ} (G : Graph n) (D : ℕ) : Prop :=
  ∀ v, (G v).Nodup ∧ (G v).length ≤ D ∧ v ∉ G v ∧
    ∀ u, u ∈ G v ↔ v ∈ G u

def within {n : ℕ} (G : Graph n) (v : Fin n) : ℕ → Fin n → Prop
  | 0, u => u = v
  | r + 1, u => within G v r u ∨ ∃ w ∈ G u, within G v r w

/-- A fixed rule for rooted balls. At fixed radius and degree there are
only finitely many realizable types. Neither identifiers nor random
bits are part of the rule. -/
structure Task where
  degree : ℕ
  inputs : ℕ
  outputs : ℕ
  radius : ℕ
  accept : ∀ m : ℕ, Fin m → (Fin m → ℕ → Fin m → Prop) →
    (Fin m → Fin inputs) → (Fin m → Fin outputs) → Prop

/-- Abstractly number the vertices of each induced ball. Existence of
an accepting numbering makes this invariant under renaming vertices.
The ternary relation records internal edges and their local port indices. -/
def correct (P : Task) {n : ℕ} (G : Graph n) (I : Fin n → Fin P.inputs)
    (O : Fin n → Fin P.outputs) : Prop :=
  ∀ v : Fin n, ∃ (m : ℕ) (e : Fin m → Fin n) (root : Fin m),
    Function.Injective e ∧ e root = v ∧
    (∀ u, (∃ i, e i = u) ↔ within G v P.radius u) ∧
    P.accept m root (fun i j k => (G (e i))[j]? = some (e k)) (I ∘ e) (O ∘ e)

abbrev Coins (n b : ℕ) := Fin n → Fin b → Bool
abbrev Reply (P : Task) (b : ℕ) := ℕ × ℕ × Fin P.inputs × (Fin b → Bool)

/-- With uncharged local computation, use a decision tree given by its
response to each transcript. A query specifies a transcript index and
an outgoing port there. The same tree serves all roots on size n. -/
abbrev Strategy (P : Task) (b : ℕ) :=
  List (Reply P b) → Fin P.outputs ⊕ (ℕ × ℕ)

/-- The list of actual vertices is internal to the experiment. Only
identifier, degree, input and the vertex's persistent random string
are visible to the algorithm. The root is visited from the start. -/
def query (P : Task) {n b : ℕ} (A : Strategy P b) (G : Graph n)
    (I : Fin n → Fin P.inputs) (id : Fin n → ℕ) (ω : Coins n b) :
    ℕ → List (Fin n) → Option (Fin P.outputs × ℕ)
  | 0, _ => none
  | fuel + 1, seen =>
    match A (seen.map fun u => (id u, (G u).length, I u, ω u)) with
    | .inl out => some (out, seen.toFinset.card)
    | .inr (j, port) => do
      let u ← seen[j]?
      let v ← (G u)[port]?
      query P A G I id ω fuel (seen ++ [v])

/-- Count a tape assignment as successful only if the outputs at all
vertices simultaneously form a legal labeling. -/
def highProbability {n b : ℕ} (ok : Coins n b → Prop) : Prop := by
  classical
  exact n * (Finset.univ.filter fun ω => ¬ ok ω).card ≤ Fintype.card (Coins n b)

/-- Size n and the identifier range are known. Any number of local steps
is allowed, but every run must finish within the volume budget, even on
coins giving a wrong answer. At fixed size the graph, label, identifier
and bounded random-string spaces are finite, so a common fuel suffices. -/
def attainable (P : Task) (n budget : ℕ) : Prop :=
  ∃ (b fuel : ℕ) (A : Strategy P b),
    ∀ (G : Graph n) (I : Fin n → Fin P.inputs) (id : Fin n → ℕ),
      bounded G P.degree → Function.Injective id → (∀ v, id v < n^3) →
        let result := fun (ω : Coins n b) (v : Fin n) => query P A G I id ω fuel [v]
        (∀ ω v, ∃ out cost, result ω v = some (out, cost) ∧ cost ≤ budget) ∧
        highProbability (n := n) (b := b) (fun ω =>
          ∃ O : Fin n → Fin P.outputs, correct P G I O ∧
            ∀ v, ∃ cost, result ω v = some (O v, cost))

/-- The worst-case envelope includes every positive size at most n.
Using error 1/n and a finite random-bit cutoff is the usual normalization:
truncate the per-node strings at a high-probability bound, and pad with
isolated vertices by a constant factor to absorb constant error factors.
Cubic identifiers are a fixed polynomial namespace. -/
def optimal (P : Task) (V : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ s : ℕ, 1 ≤ s → s ≤ n → attainable P s (V n)) ∧
    ∀ k : ℕ, (∀ s : ℕ, 1 ≤ s → s ≤ n → attainable P s k) → V n ≤ k

def iterLog : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + iterLog fuel n.log2

/-- Integer binary logarithms suffice for both strict growth comparisons.
The two inequalities express ω(log* n) and o(log n), respectively. -/
theorem main : ∃ (P : Task) (V : ℕ → ℕ),
    0 < P.degree ∧ 0 < P.inputs ∧ 0 < P.outputs ∧ optimal P V ∧
    ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      C * iterLog n n < V n ∧ C * V n < n.log2 := by
  sorry

end OMA.S_e_volume_randomized_gap
