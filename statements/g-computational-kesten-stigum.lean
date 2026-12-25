import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Computational Kesten–Stigum threshold

Source: https://vaclavrozhon.github.io/TCS500/ (TCS-6684)
See https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupC/Average.lean#L50
The desk asks for impossibility, i.e. the negation of the card's existence question.
Credit: @huynd2210
-/

namespace OMA.S_g_computational_kesten_stigum

noncomputable section

abbrev Bits := List Bool

/-- A bit machine with an endmarked read-only input and
one binary work tape. A fixed number of tapes and any finite alphabet
can be simulated on this model with polynomial overhead. -/
inductive Instruction (q : ℕ) where
  | halt
  | go (next : Fin (q + 1)) (readMove workMove : Option Bool) (write : Bool) (emit : Option Bool)

inductive Symbol where
  | left | data (bit : Bool) | right

/-- The transition sees the state, input symbol, work bit, left boundary
flag and a fresh independent coin. A step may append one output bit. -/
abbrev Machine (q : ℕ) :=
  Fin (q + 1) → Symbol → Bool → Bool → Bool → Instruction q

structure Config (q : ℕ) where
  state : Fin (q + 1)
  input : ℕ
  head : ℕ
  tape : ℕ → Bool
  output : Bits
  done : Bool

def move (i : ℕ) : Option Bool → ℕ
  | none => i
  | some true => i + 1
  | some false => i - 1

def readAt (x : Bits) : ℕ → Symbol
  | 0 => .left
  | i + 1 => match x[i]? with
    | none => .right
    | some b => .data b

def step {q : ℕ} (M : Machine q) (x : Bits) (s : Config q) (coin : Bool) : Config q :=
  if s.done then s else
  match M s.state (readAt x s.input) (s.tape s.head) (decide (s.head = 0)) coin with
  | .halt => { s with done := true }
  | .go next r w b out =>
    ⟨next, min (x.length + 1) (move s.input r), move s.head w,
      Function.update s.tape s.head b, out.toList ++ s.output, false⟩

/-- Exactly t fair bits suffice to simulate t steps. After a halt the remaining
bits are ignored. The output is stored in reverse order during execution. -/
def run {q t : ℕ} (M : Machine q) (x : Bits) (coins : Fin t → Bool) : Option Bits :=
  let init : Config q := ⟨0, 0, 0, fun _ => false, [], false⟩
  let s := (List.ofFn coins).foldl (step M x) init
  if s.done then some s.output.reverse else none

def unary (n : ℕ) : Bits := List.replicate n true ++ [false]

abbrev Labels (n q : ℕ) := Fin n → Fin q
abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

/-- One available edge per unordered pair, with the smaller endpoint first. -/
def pairs (n : ℕ) : Edges n :=
  Finset.univ.filter fun e => e.1 < e.2

def graphInput {n : ℕ} (G : Edges n) : Bits :=
  unary n ++ (List.ofFn fun i : Fin n =>
    List.ofFn fun j : Fin n => decide ((min i j, max i j) ∈ G)).flatten

/-- Concatenated unary labels, each terminated by a zero. -/
def encode {n q : ℕ} (z : Labels n q) : Bits :=
  (List.ofFn z).flatMap fun i => unary i.val

def mean {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

/-- Relabeling is done only when assessing the output. -/
def overlap {n q : ℕ} (σ z : Labels n q) : ℝ :=
  sSup {x : ℝ | ∃ π : Equiv.Perm (Fin q),
    x = ((Finset.univ.filter fun i => σ i = π (z i)).card : ℝ) / n}

def mass {n q : ℕ} (a b : ℚ) (σ : Labels n q) (G : Edges n) : ℝ :=
  ∏ e ∈ pairs n,
    let p : ℝ := (if σ e.1 = σ e.2 then (a : ℝ) else (b : ℝ)) / n
    if e ∈ G then p else 1 - p

def valid {m : ℕ} (M : Machine m) (q K d : ℕ) : Prop :=
  ∀ n : ℕ, ∀ G ∈ (pairs n).powerset, ∀ coins : Fin (K * (n + 1)^d) → Bool,
    ∃ z : Labels n q, run M (graphInput G) coins = some (encode z)

/-- Uniform i.i.d. labels, then conditionally independent edges, then a
uniform coin string. The machine is shown only the size and adjacency matrix. -/
def expected {m : ℕ} (M : Machine m) (q : ℕ) (a b : ℚ) (n t : ℕ) : ℝ :=
  mean fun σ : Labels n q =>
    ∑ G ∈ (pairs n).powerset, mass a b σ G *
      mean fun coins : Fin t → Bool =>
        ∑ z : Labels n q,
          if run M (graphInput G) coins = some (encode z) then overlap σ z else 0

/-- Below the strict threshold there is no fixed positive advantage over
chance in expected overlap for all sufficiently large n. -/
theorem main : ¬ ∃ (q : ℕ) (a b : ℚ) (δ : ℝ) (m : ℕ) (M : Machine m) (K d N : ℕ),
    5 ≤ q ∧ 0 < b ∧ b < a ∧ 0 < δ ∧
    (a - b)^2 < (q : ℚ) * (a + ((q - 1 : ℕ) : ℚ) * b) ∧
    0 < K ∧ valid M q K d ∧
    ∀ n : ℕ, N ≤ n → 1 ≤ n → a ≤ (n : ℚ) →
      1 / (q : ℝ) + δ ≤ expected M q a b n (K * (n + 1)^d) := by
  sorry

end

end OMA.S_g_computational_kesten_stigum
