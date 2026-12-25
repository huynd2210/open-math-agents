import Mathlib.Computability.Partrec
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Effective classification of polynomially testable hereditary graph properties

Source: https://vaclavrozhon.github.io/TCS500/ (TCS-6630)
Sampling convention: https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupD/GraphTargets.lean#L68
-/
-- Credit: @huynd2210

namespace OMA.S_g_classify_polytestable_hereditary

abbrev Matrix (n : ℕ) := Fin n → Fin n → Bool
abbrev Patterns := List ((k : ℕ) × Matrix k)
abbrev Input := List (ℕ × List Bool)

variable {n : ℕ}

def Simple (G : Matrix n) : Prop :=
  (∀ i, G i i = false) ∧ ∀ i j, G i j = G j i

/-- Orders and complete row-major adjacency matrices. This finite list format
and delimited binary strings are computably interconvertible. -/
def encodeList (F : Patterns) : Input :=
  F.map fun H => (H.1, (List.ofFn fun i => List.ofFn (H.2 i)).flatten)

/-- Both edges and nonedges must be preserved. In particular a pattern of
order zero has a copy in every sample, while an empty list has none. -/
def Contains (F : Patterns) (G : Matrix n) (S : Set (Fin n)) : Prop :=
  ∃ H ∈ F, ∃ f : Fin H.1 → Fin n, Function.Injective f ∧
    (∀ i, f i ∈ S) ∧ ∀ i j, H.2 i j = G (f i) (f j)

noncomputable def edits (G H : Matrix n) : ℕ :=
  Nat.card {p : Fin n × Fin n // p.1 < p.2 ∧ G p.1 p.2 ≠ H p.1 p.2}

/-- If there is no admissible comparison graph, every graph is far. -/
def Far (F : Patterns) (G : Matrix n) (ε : ℚ) : Prop :=
  ∀ H : Matrix n, Simple H → ¬ Contains F H Set.univ →
    ε * (n : ℚ) ^ 2 < (edits G H : ℚ)

/-- Each of the n choose m samples has the same probability. Rejection means
finding an induced forbidden pattern inside the sample. -/
noncomputable def rejects (F : Patterns) (G : Matrix n) (m : ℕ) : ℕ :=
  Nat.card {S : Finset (Fin n) // S.card = m ∧ Contains F G (↑S : Set (Fin n))}

def PolynomialSampling (F : Patterns) : Prop :=
  ∃ C a : ℕ, 1 ≤ C ∧ 1 ≤ a ∧ ∀ ε : ℚ, 0 < ε → ε < 1 →
    ∀ n : ℕ, 1 ≤ n → ∀ G : Matrix n, Simple G → Far F G ε →
      let m := min n ⌈(C : ℚ) / ε ^ a⌉₊
      2 * n.choose m ≤ 3 * rejects F G m

/-- A single total algorithm decides the property on all valid input lists.
No time bound or computation of the sampling constants is required. -/
theorem main :
    ∃ classifier : Input → Bool, Computable classifier ∧
      ∀ F : Patterns, (∀ H ∈ F, Simple H.2) →
        (classifier (encodeList F) = true ↔ PolynomialSampling F) := by
  sorry

end OMA.S_g_classify_polytestable_hereditary
