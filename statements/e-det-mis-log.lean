import Mathlib.Computability.Partrec

/-!
# Deterministic MIS in O(log n) LOCAL rounds

Source: https://arxiv.org/abs/2410.19516
Model conventions: TCS500, TCS6506
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Network.lean#L56
Credit: @huynd2210
-/

namespace OMA.S_e_det_mis_log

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

def maxDegree (P : Ports n) : ℕ :=
  (List.ofFn fun i => (P i).length).foldl max 0

def initial (P : Ports n) (uid : Fin n → ℕ) (i : Fin n) : List ℕ :=
  [n, uid i, (P i).length, maxDegree P] ++ (P i).map uid

/-- Independence together with domination of all unselected vertices. -/
def MaximalIndependent (P : Ports n) (chosen : Fin n → Bool) : Prop :=
  (∀ i, chosen i = true → ∀ j ∈ P i, chosen j = false) ∧
  ∀ i, chosen i = false → ∃ j ∈ P i, chosen j = true

/-- The same total computable transition and constant work at every size and degree. -/
theorem main :
    ∃ (A : Rule) (C : ℕ), Computable A ∧ 0 < C ∧
      ∀ (n : ℕ) (P : Ports n) (uid : Fin n → ℕ), 1 ≤ n → Valid P uid →
        ∃ chosen : Fin n → Bool, MaximalIndependent P chosen ∧
          ∀ i, (run A P (initial P uid) (C * ((n + 1).log2 + 1)) i).2.2 =
            some (if chosen i then 1 else 0) := by
  sorry

end OMA.S_e_det_mis_log
