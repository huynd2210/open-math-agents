import Mathlib.Computability.Partrec
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# (Δ+1)-colouring in the LOCAL model below √Δ dependence

Source: https://arxiv.org/abs/2610.16575
Model conventions: TCS500, TCS0524
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Network.lean#L67
Credit: @huynd2210
-/

namespace OMA.S_e_coloring_sqrt_delta

/-- Each vertex lists its neighbors once, in its own port order.
The vertex indices are for the execution semantics only. -/
abbrev Ports (n : ℕ) := Fin n → List (Fin n)

variable {n : ℕ}

def Valid (P : Ports n) (uid : Fin n → ℕ) : Prop :=
  Function.Injective uid ∧
  ∀ i, 1 ≤ uid i ∧ uid i ≤ n ^ 2 ∧ (P i).Nodup ∧ i ∉ P i ∧
    ∀ j, j ∈ P i ↔ i ∈ P j

/-- State, outgoing messages in port order, and optional final answer.
A natural number can encode any finite message, with zero for silence. -/
abbrev Reply := List ℕ × List ℕ × Option ℕ
abbrev Rule := (List ℕ × List ℕ) → Reply

/-- On input port j of vertex i we read the message addressed to i
by that neighbor, using the neighbor's own ordering of its ports. -/
def inbox (P : Ports n) (prev : Fin n → Reply) (i : Fin n) : List ℕ :=
  (P i).map fun j => (prev j).2.1.getD ((P j).idxOf i) 0

/-- All vertices act simultaneously. A node may send its last messages
when answering, then stays silent and keeps its output. -/
def run (A : Rule) (P : Ports n) (input : Fin n → List ℕ) : ℕ → Fin n → Reply
  | 0, i => A (input i, [])
  | t + 1, i =>
    let prev := run A P input t
    match (prev i).2.2 with
    | some a => ([], [], some a)
    | none => A ((prev i).1, inbox P prev i)

/-- Iterating the ceiling of the binary logarithm down to one takes at
most n steps, since every step above one strictly decreases the argument. -/
def logSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m ≤ 1 then 0 else 1 + logSteps fuel ((m - 1).log2 + 1)

def logStar (n : ℕ) : ℕ := logSteps n n

/-- Nodes initially know the supplied degree bound but no neighbor identifiers. -/
def initial (P : Ports n) (uid : Fin n → ℕ) (Δ : ℕ) (i : Fin n) : List ℕ :=
  [n, uid i, (P i).length, Δ]

noncomputable def deadline (C n Δ : ℕ) (ε : ℝ) : ℕ :=
  ⌈(C : ℝ) * ((Δ : ℝ) ^ ((1 : ℝ) / 2 - ε) + (logStar n : ℝ))⌉₊

/-- Use colors numbered from zero through Δ. The same transition, constant
and positive exponent improvement must work for all graphs and degree bounds. -/
theorem main :
    ∃ (A : Rule) (C : ℕ) (ε : ℝ), Computable A ∧ 0 < C ∧ 0 < ε ∧ ε < 1 / 2 ∧
      ∀ (n Δ : ℕ) (P : Ports n) (uid : Fin n → ℕ), 1 ≤ n → 2 ≤ Δ →
        Valid P uid → (∀ i, (P i).length ≤ Δ) →
        ∃ color : Fin n → Fin (Δ + 1),
          (∀ i, (run A P (initial P uid Δ) (deadline C n Δ ε) i).2.2 =
            some (color i).val) ∧
          ∀ i, ∀ j ∈ P i, color i ≠ color j := by
  sorry

end OMA.S_e_coloring_sqrt_delta
