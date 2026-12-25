import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.Lattice.Nat

/-!
# Polylog-space one-pass streaming estimate of LIS length

Source: https://sublinear.info/index.php?title=Open_Problems:44
Precise one-pass variant: TCS500, TCS-0969
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Streams.lean#L153
Credit: @huynd2210
-/

namespace OMA.S_e_lis_stream

abbrev Bits := List Bool

/-- Binary integers and a self-delimiting encoding for stream items. -/
def binary (n : ℕ) : Bits :=
  (List.range (n.log2 + 1)).reverse.map n.testBit

def item (n : ℕ) : Bits :=
  let w := binary n
  List.replicate w.length true ++ (false :: w)

/-- One finite control, a read-only input stream and one binary work tape.
A fixed number of tapes and any fixed finite alphabet can be encoded in
tracks of a single tape with constant space overhead. -/
structure Action (q : ℕ) where
  next : Fin (q + 1)
  write : Bool
  move : Option Bool
  advance : Bool
  emit : Option Bool

/-- The transition sees just the state, current input bit (none at the end),
current work bit, the left boundary flag, and one fresh private coin.
Returning none requests termination. -/
abbrev Machine (q : ℕ) :=
  Fin (q + 1) → Option Bool → Bool → Bool → Bool → Option (Action q)

structure Config (q : ℕ) where
  state : Fin (q + 1)
  tape : ℕ → Bool
  head : ℕ
  peak : ℕ
  cursor : ℕ
  passes : ℕ
  output : Bits
  done : Bool

variable {q : ℕ}

/-- Only an advance at the end marker can rewind the stream. Once final
output begins, the machine cannot start another pass. The transition table
cannot inspect the bookkeeping fields or read the output. -/
def step (M : Machine q) (input : Bits) (s : Config q) (coin : Bool) : Config q :=
  if s.done then s else
  let x := input[s.cursor]?
  match M s.state x (s.tape s.head) (decide (s.head = 0)) coin with
  | none => { s with done := x.isNone }
  | some a =>
    let h := match a.move with
      | none => s.head
      | some false => s.head - 1
      | some true => s.head + 1
    let rewind := x.isNone && a.advance && s.output.isEmpty
    let out := if x.isNone && !rewind then a.emit.toList ++ s.output else s.output
    { state := a.next
      tape := Function.update s.tape s.head a.write
      head := h
      peak := max s.peak (h + 1)
      cursor := if rewind then 0 else if a.advance && x.isSome then s.cursor + 1 else s.cursor
      passes := if rewind then s.passes + 1 else s.passes
      output := out
      done := false }

def run {t : ℕ} (M : Machine q) (input : Bits) (coins : Fin t → Bool) : Config q :=
  let init : Config q := ⟨0, fun _ => false, 0, 1, 0, 1, [], false⟩
  (List.ofFn coins).foldl (step M input) init

/-- On each fixed input, termination on every coin history gives a finite
execution tree by finite branching. Padding shorter runs with ignored bits
preserves probabilities. Peak space and pass count are monotone, so their
final values bound every intermediate step, even on incorrect runs. -/
def Meets (M : Machine q) (input : Bits) (space passes : ℕ)
    (wellFormed correct : Bits → Prop) : Prop :=
  ∃ t : ℕ,
    (∀ coins : Fin t → Bool,
      let r := run M input coins
      r.done = true ∧ r.passes ≤ passes ∧
        q.log2 + 1 + r.peak + r.output.length ≤ space ∧ wellFormed r.output.reverse) ∧
    2 * 2 ^ t ≤ 3 * Nat.card {coins : Fin t → Bool // correct (run M input coins).output.reverse}

/-- Sublist preserves positions but may skip items. Equal values cannot
both appear in a strictly increasing subsequence. -/
noncomputable def lis (xs : List ℕ) : ℕ :=
  sSup {k : ℕ | ∃ ys : List ℕ, ys.Sublist xs ∧ ys.Pairwise (· < ·) ∧ ys.length = k}

/-- The length is given as a header before the first item. The final integer
must be an underestimate within a factor two with probability at least 2/3. -/
theorem main :
    ∃ (q : ℕ) (M : Machine q) (C k : ℕ), 0 < C ∧
      ∀ (n : ℕ) (xs : List ℕ), 1 ≤ n → xs.length = n → (∀ x ∈ xs, 1 ≤ x ∧ x ≤ n) →
        Meets M (item n ++ xs.flatMap item) (C * ((n + 1).log2 + 1) ^ k) 1
          (fun out => ∃ a : ℕ, out = binary a)
          (fun out => ∃ a : ℕ, out = binary a ∧ a ≤ lis xs ∧ lis xs ≤ 2 * a) := by
  sorry

end OMA.S_e_lis_stream
