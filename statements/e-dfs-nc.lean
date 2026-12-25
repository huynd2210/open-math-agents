import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log

/-!
# Depth-first search in deterministic NC

Source: https://arxiv.org/abs/2506.14974
Parent array convention: TCS500, TCS-7172
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Uniform.lean#L15
Credit: @huynd2210
-/

namespace OMA.S_e_dfs_nc

abbrev Bits := List Bool

def fixed (w x : ℕ) : Bits :=
  (List.range w).reverse.map x.testBit

/-- A self-delimiting binary natural number, including a one-bit payload for zero. -/
def number (x : ℕ) : Bits :=
  let w := x.log2 + 1
  List.replicate w true ++ (false :: fixed w x)

/-! A logspace transducer on an endmarked unary input. The output tape is
write-only. One semi-infinite binary work tape suffices, since any fixed
collection of tapes over finite alphabets can be represented in tracks. -/

inductive Symbol where
  | left | one | right

structure Command (q : ℕ) where
  state : Fin (q + 1)
  inputMove : Option Bool
  workMove : Option Bool
  write : Bool
  emit : Option Bool

/-- A finite deterministic table. The last two arguments are the work bit
and the flag for the left boundary. No numerical position is visible. -/
abbrev Writer (q : ℕ) :=
  Fin (q + 1) → Symbol → Bool → Bool → Option (Command q)

structure Config (q : ℕ) where
  state : Fin (q + 1)
  input : ℕ
  head : ℕ
  cells : ℕ → Bool
  used : ℕ
  out : Bits
  halted : Bool

def move (p : ℕ) : Option Bool → ℕ
  | none => p
  | some false => p - 1
  | some true => p + 1

def step {q : ℕ} (M : Writer q) (n : ℕ) (s : Config q) : Config q :=
  if s.halted then s else
  let sym := if s.input = 0 then Symbol.left else
    if s.input ≤ n then Symbol.one else Symbol.right
  match M s.state sym (s.cells s.head) (decide (s.head = 0)) with
  | none => { s with halted := true }
  | some cmd =>
    let h := move s.head cmd.workMove
    { state := cmd.state
      input := min (n + 1) (move s.input cmd.inputMove)
      head := h
      cells := Function.update s.cells s.head cmd.write
      used := max s.used (h + 1)
      out := cmd.emit.toList ++ s.out
      halted := false }

def Writes {q : ℕ} (M : Writer q) (n space : ℕ) (code : Bits) : Prop :=
  let init : Config q := ⟨0, 0, 0, fun _ => false, 1, [], false⟩
  ∃ t : ℕ,
    let s := (step M n)^[t] init
    s.halted = true ∧ s.used ≤ space ∧ s.out.reverse = code

/-! Inputs have the first wire numbers. Each subsequent gate appends one wire.
Circuit codes give the gate count, a tagged record for each gate, the output
count and the designated wire numbers, all in topological order. -/

inductive Gate where
  | bit (b : Bool)
  | neg (i : ℕ)
  | conj (i j : ℕ)
  | disj (i j : ℕ)

def Gate.args : Gate → List ℕ
  | .bit _ => []
  | .neg i => [i]
  | .conj i j | .disj i j => [i, j]

def Gate.tag : Gate → ℕ
  | .bit false => 0
  | .bit true => 1
  | .neg _ => 2
  | .conj _ _ => 3
  | .disj _ _ => 4

def Gate.eval (w : Bits) : Gate → Bool
  | .bit b => b
  | .neg i => !(w.getD i false)
  | .conj i j => w.getD i false && w.getD j false
  | .disj i j => w.getD i false || w.getD j false

structure Circuit where
  gates : List Gate
  outputs : List ℕ

def Circuit.code (c : Circuit) : Bits :=
  number c.gates.length ++ c.gates.flatMap (fun g => (g.tag :: g.args).flatMap number) ++
    number c.outputs.length ++ c.outputs.flatMap number

def Circuit.Valid (c : Circuit) (m : ℕ) : Prop :=
  (∀ i : Fin c.gates.length, ∀ j ∈ (c.gates.get i).args, j < m + i.val) ∧
  ∀ j ∈ c.outputs, j < m + c.gates.length

def Circuit.eval (c : Circuit) (x : Bits) : Bits :=
  let w := c.gates.foldl (fun w g => w ++ [g.eval w]) x
  c.outputs.map (fun j => w.getD j false)

def Circuit.depth (c : Circuit) (m : ℕ) : ℕ :=
  let depths := c.gates.foldl (fun (d : List ℕ) g =>
    d ++ [1 + (g.args.map (fun j => d.getD j 0)).foldl max 0]) (List.replicate m 0)
  depths.foldl max 0

/-- The writer and all bounds are fixed before the family index n.
The circuit is generated from n alone, independently of its input bits. -/
def UniformNC (inputs : ℕ → ℕ) (spec : ℕ → Bits → Bits → Prop) : Prop :=
  ∃ (q : ℕ) (M : Writer q) (C a k : ℕ), 0 < C ∧ 0 < a ∧ 0 < k ∧
    ∀ n : ℕ, ∃ c : Circuit,
      let L := (n + 1).log2 + 1
      Writes M n (C * L) c.code ∧ c.Valid (inputs n) ∧
      c.gates.length ≤ C * (n + 2) ^ a ∧ c.depth (inputs n) ≤ C * L ^ k ∧
      ∀ x : Bits, x.length = inputs n → spec n x (c.eval x)

abbrev Graph (n : ℕ) := Fin n → Fin n → Bool
abbrev Parents (n : ℕ) := Fin n → Option (Fin n)

variable {n : ℕ}

def Simple (G : Graph n) : Prop :=
  (∀ i, G i i = false) ∧ ∀ i j, G i j = G j i

def matrix (G : Graph n) : Bits :=
  (List.ofFn fun i => List.ofFn (G i)).flatten

/-- Zero denotes a root and j+1 denotes vertex j. For positive n the width
is the ceiling of log₂(n+1). -/
def parentBits (p : Parents n) : Bits :=
  (List.ofFn fun i => fixed (n.log2 + 1) ((p i).elim 0 (fun j => j.val + 1))).flatten

def up (p : Parents n) (i : Option (Fin n)) : Option (Fin n) := i.bind p

def Ancestor (p : Parents n) (i j : Fin n) : Prop :=
  ∃ k : ℕ, (up p)^[k] (some j) = some i

/-- Parent links are graph edges and terminate. Comparability on every
edge precludes cross edges and forces one tree per connected component. -/
def DFS (G : Graph n) (p : Parents n) : Prop :=
  (∀ i j, p i = some j → G i j = true) ∧
  (∀ i, ∃ k : ℕ, (up p)^[k] (some i) = none) ∧
  ∀ i j, G i j = true → Ancestor p i j ∨ Ancestor p j i

/-- Roots and neighbor orders are free. The matrix need only be handled
correctly when it represents a simple undirected graph. -/
theorem main :
    UniformNC (fun n => n * n) (fun n x y =>
      y.length = n * (n.log2 + 1) ∧
      ∀ G : Graph n, Simple G → x = matrix G →
        ∃ p : Parents n, y = parentBits p ∧ DFS G p) := by
  sorry

end OMA.S_e_dfs_nc
