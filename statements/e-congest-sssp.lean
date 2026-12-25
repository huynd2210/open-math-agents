import Mathlib.Computability.Partrec
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Exact SSSP in Õ(√n + D) CONGEST rounds

Source: https://link.springer.com/article/10.1007/s00446-021-00412-8
Undirected version and model conventions: TCS500, TCS6555
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Network.lean#L79
Credit: @huynd2210
-/

namespace OMA.S_e_congest_sssp

abbrev Ports (n : ℕ) := Fin n → List (Fin n)
abbrev Weights (n : ℕ) := Fin n → Fin n → ℕ

variable {n : ℕ}

/-- The list contains all vertices of the walk after the initial vertex. -/
def Walk (P : Ports n) (i j : Fin n) (vs : List (Fin n)) : Prop :=
  (i :: vs).getLast? = some j ∧ (i :: vs).IsChain (fun u v => v ∈ P u)

def Valid (b : ℕ) (P : Ports n) (w : Weights n) (uid : Fin n → ℕ) : Prop :=
  Function.Injective uid ∧
  (∀ i, 1 ≤ uid i ∧ uid i ≤ n ^ 2 ∧ (P i).Nodup ∧ i ∉ P i ∧
    ∀ j ∈ P i, i ∈ P j ∧ w i j = w j i ∧ w i j ≤ n ^ b) ∧
  ∀ i j, ∃ vs, Walk P i j vs

/-- Communication uses the unweighted hop diameter. -/
noncomputable def diameter (P : Ports n) : ℕ :=
  sSup {d : ℕ | ∃ i j, d = sInf {k : ℕ | ∃ vs, Walk P i j vs ∧ vs.length = k}}

noncomputable def distance (P : Ports n) (w : Weights n) (s i : Fin n) : ℕ :=
  sInf {d : ℕ | ∃ vs, Walk P s i vs ∧ ((s :: vs).zipWith w vs).sum = d}

/-- A node sees its own incident edges in port order, with the neighbor
identifiers and weights, as well as the public parameters and source ID. -/
def initial (b : ℕ) (P : Ports n) (w : Weights n) (uid : Fin n → ℕ)
    (s i : Fin n) : List ℕ :=
  [n, uid i, b, uid s, (P i).length] ++ (P i).flatMap (fun j => [uid j, w i j])

/-- Private state, one outgoing message per port, and an optional final answer. -/
abbrev Reply := List ℕ × List ℕ × Option ℕ
abbrev Rule := (List ℕ × List ℕ × List Bool) → Reply

/-- A fixed width of W bits per directed link, with zero as the default. -/
def inbox (P : Ports n) (W : ℕ) (prev : Fin n → Reply) (i : Fin n) : List ℕ :=
  (P i).map fun j => (prev j).2.1.getD ((P j).idxOf i) 0 % (2 ^ W)

/-- Independent private k-bit strings, including the initial local computation.
A total coin-reading machine has a finite computation tree at any fixed local
input. For fixed n and b we can explore all instances to the worst-case round
bound (using D ≤ n), so a computable k(n) suffices. Unused bits are ignored. -/
abbrev Tapes (n T k : ℕ) := Fin (T + 1) → Fin n → Fin k → Bool

def bitsAt {T k : ℕ} (ω : Tapes n T k) (t : ℕ) (i : Fin n) : List Bool :=
  if h : t < T + 1 then List.ofFn (ω ⟨t, h⟩ i) else []

def run {T k : ℕ} (A : Rule) (P : Ports n) (input : Fin n → List ℕ)
    (W : ℕ) (ω : Tapes n T k) : ℕ → Fin n → Reply
  | 0, i => A (input i, [], bitsAt ω 0 i)
  | t + 1, i =>
    let prev := run A P input W ω t
    match (prev i).2.2 with
    | some a => ([], [], some a)
    | none => A ((prev i).1, inbox P W prev i, bitsAt ω (t + 1) i)

/-- All executions must terminate. The failure probability for the entire
distance vector is at most 1/n³, expressed using exact counts of equal-mass tapes. -/
def Succeeds (A : Rule) (P : Ports n) (input : Fin n → List ℕ) (W T k : ℕ)
    (target : Fin n → ℕ) : Prop :=
  let out := fun (ω : Tapes n T k) (i : Fin n) => (run A P input W ω T i).2.2
  (∀ ω i, ∃ d, out ω i = some d) ∧
  n ^ 3 * Nat.card {ω : Tapes n T k // ∃ i, out ω i ≠ some (target i)} ≤
    Nat.card (Tapes n T k)

theorem main :
    ∀ b : ℕ, 1 ≤ b → ∃ (A : Rule) (coins : ℕ → ℕ) (B K c : ℕ),
      Computable A ∧ Computable coins ∧ 0 < B ∧ 0 < K ∧
      ∀ (n : ℕ) (P : Ports n) (w : Weights n) (uid : Fin n → ℕ) (s : Fin n),
        2 ≤ n → Valid b P w uid →
        let L := (n + 1).log2 + 1
        Succeeds A P (initial b P w uid s) (B * L)
          (K * (Nat.sqrt n + diameter P) * L ^ c) (coins n) (distance P w s) := by
  sorry

end OMA.S_e_congest_sssp
