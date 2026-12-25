import Mathlib.Computability.Partrec
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Subquadratic coloring in O(log* n) LOCAL rounds

Source: https://jukkasuomela.fi/open/ (LOCAL model, vertex coloring)
We use polynomial identifiers and the port and log-star conventions of TCS500,
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Network.lean#L63
Credit: @huynd2210
-/

namespace OMA.S_e_local_subquadratic_colouring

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

/-- A common palette of size O(Δ^(2-ε)). An edgeless graph needs just one color. -/
noncomputable def palette (K Δ : ℕ) (ε : ℝ) : ℕ :=
  if Δ = 0 then 1 else ⌈(K : ℝ) * (Δ : ℝ) ^ ((2 : ℝ) - ε)⌉₊

/-- All nodes know n and the maximum degree. The time constant, palette
multiplier and power saving are chosen independently of both parameters. -/
theorem main :
    ∃ (A : Rule) (C K : ℕ) (ε : ℝ), Computable A ∧ 0 < C ∧ 0 < K ∧ 0 < ε ∧
      ∀ (n : ℕ) (P : Ports n) (uid : Fin n → ℕ), 1 ≤ n → Valid P uid →
        let Δ := (List.ofFn fun i => (P i).length).foldl max 0
        ∃ color : Fin n → Fin (palette K Δ ε),
          (∀ i, (run A P (initial P uid Δ) (C * logStar n) i).2.2 =
            some (color i).val) ∧
          ∀ i, ∀ j ∈ P i, color i ≠ color j := by
  sorry

end OMA.S_e_local_subquadratic_colouring
