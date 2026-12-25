import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Basic

/-!
# Is there a language in NP without polynomial-size circuits?

Source: https://arxiv.org/abs/2611.16096
TCS500, TCS-0021: https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Circuits.lean#L56
Credit: @huynd2210
-/

namespace OMA.S_np_not_in_ppoly

abbrev Bits := List Bool

/-- A deterministic bit machine with an endmarked read-only input and
one binary work tape. A fixed number of tapes and any finite alphabet
can be simulated on this model with polynomial overhead. -/
inductive Instruction (q : ℕ) where
  | halt (answer : Bool)
  | go (next : Fin (q + 1)) (readMove workMove : Option Bool) (write : Bool)

inductive Symbol where
  | left | data (bit : Bool) | right

/-- The transition sees the state, input symbol, work bit and left boundary flag. -/
abbrev Machine (q : ℕ) :=
  Fin (q + 1) → Symbol → Bool → Bool → Instruction q

structure Config (q : ℕ) where
  state : Fin (q + 1)
  input : ℕ
  head : ℕ
  tape : ℕ → Bool
  answer : Option Bool

def move (i : ℕ) : Option Bool → ℕ
  | none => i
  | some true => i + 1
  | some false => i - 1

def readAt (x : Bits) : ℕ → Symbol
  | 0 => .left
  | i + 1 => match x[i]? with
    | none => .right
    | some b => .data b

def step {q : ℕ} (M : Machine q) (x : Bits) (s : Config q) : Config q :=
  if s.answer.isSome then s else
  match M s.state (readAt x s.input) (s.tape s.head) (decide (s.head = 0)) with
  | .halt b => { s with answer := some b }
  | .go next r w b =>
    ⟨next, min (x.length + 1) (move s.input r), move s.head w,
      Function.update s.tape s.head b, none⟩

/-- A halted answer persists, so inspecting the final configuration tests
whether the prescribed answer was returned by the deadline. -/
def run {q : ℕ} (M : Machine q) (x : Bits) (t : ℕ) : Option Bool :=
  let init : Config q := ⟨0, 0, 0, fun _ => false, none⟩
  ((step M x)^[t] init).answer

/-- Prefix the concatenation by the unary length of the instance and a delimiter. -/
def pair (x y : Bits) : Bits := List.replicate x.length true ++ (false :: (x ++ y))

/-- One total polynomial-time verifier on encoded pairs, with a separate
polynomial bound on the number of witness bits. -/
def InNP (L : Bits → Prop) : Prop :=
  ∃ (q : ℕ) (M : Machine q) (A a B b : ℕ), 0 < A ∧ 0 < B ∧
    (∀ z : Bits, ∃ d : Bool, run M z (A * (z.length + 1)^a) = some d ∧
      (d = true → ∃ x y, z = pair x y)) ∧
    ∀ x : Bits, L x ↔ ∃ y : Bits, y.length ≤ B * (x.length + 1)^b ∧
      run M (pair x y) (A * ((pair x y).length + 1)^a) = some true

inductive Gate where
  | neg (i : ℕ)
  | conj (i j : ℕ)
  | disj (i j : ℕ)

def Gate.args : Gate → List ℕ
  | .neg i => [i]
  | .conj i j | .disj i j => [i, j]

def Gate.eval (w : Bits) : Gate → Bool
  | .neg i => !(w.getD i false)
  | .conj i j => w.getD i false && w.getD j false
  | .disj i j => w.getD i false || w.getD j false

structure Circuit where
  gates : List Gate
  output : ℕ

/-- At length n the inputs occupy 0 through n-1 and the two free
constants occupy n and n+1. Each new wire reads only earlier wires. -/
def Circuit.Valid (c : Circuit) (n : ℕ) : Prop :=
  (∀ i : Fin c.gates.length, ∀ j ∈ (c.gates.get i).args, j < n + 2 + i.val) ∧
  c.output < n + 2 + c.gates.length

def Circuit.eval (c : Circuit) (x : Bits) : Bool :=
  let w := c.gates.foldl (fun w g => w ++ [g.eval w]) (x ++ [false, true])
  w.getD c.output false

def Computes (L : Bits → Prop) (n : ℕ) (c : Circuit) : Prop :=
  ∀ x : Bits, x.length = n → (c.eval x = true ↔ L x)

/-- A single NP language defeats each polynomial size bound at arbitrarily
large lengths, even allowing a separate circuit at every length. -/
theorem main : ∃ L : Bits → Prop, InNP L ∧
    ∀ C k n₀ : ℕ, 1 ≤ C → 1 ≤ k → 1 ≤ n₀ →
      ∃ n : ℕ, n₀ ≤ n ∧ ∀ c : Circuit, c.Valid n →
        c.gates.length ≤ C * (n + 1)^k → ¬ Computes L n c := by
  sorry

end OMA.S_np_not_in_ppoly
