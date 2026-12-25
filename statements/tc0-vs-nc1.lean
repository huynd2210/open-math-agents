import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log

/-!
# Is TC0 strictly weaker than NC1?

Source: https://vaclavrozhon.github.io/TCS500/ (TCS-6535)
Reference: https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Circuits.lean#L58
Credit: @huynd2210
-/

namespace OMA.S_tc0_vs_nc1

abbrev Bits := List Bool

inductive Gate where
  | neg (i : ℕ)
  | conj (wires : List ℕ)
  | disj (wires : List ℕ)
  | majority (wires : List ℕ)

def Gate.args : Gate → List ℕ
  | .neg i => [i]
  | .conj w | .disj w | .majority w => w

/-- In the bounded basis a unary AND or OR can equally be replaced by a wire. -/
def Gate.allowed (threshold : Bool) : Gate → Prop
  | .neg _ => True
  | .conj w | .disj w => w ≠ [] ∧ (threshold = true ∨ w.length ≤ 2)
  | .majority w => threshold = true ∧ w ≠ []

def Gate.eval (values : Bits) : Gate → Bool
  | .neg i => !(values.getD i false)
  | .conj w => w.all (fun i => values.getD i false)
  | .disj w => w.any (fun i => values.getD i false)
  | .majority w =>
    decide (w.length < 2 * w.countP (fun i => values.getD i false))

structure Circuit where
  gates : List Gate
  output : ℕ

/-- Wire numbers start with the input bits, then constants zero and one,
then the gates in topological order. Sharing and repeated arguments are allowed. -/
def Circuit.Valid (c : Circuit) (n : ℕ) (threshold : Bool) : Prop :=
  c.output < n + 2 + c.gates.length ∧
  ∀ i : Fin c.gates.length, (c.gates.get i).allowed threshold ∧
    ∀ j ∈ (c.gates.get i).args, j < n + 2 + i.val

def Circuit.eval (c : Circuit) (x : Bits) : Bool :=
  let v := c.gates.foldl (fun w g => w ++ [g.eval w]) (x ++ [false, true])
  v.getD c.output false

def Circuit.depth (c : Circuit) (n : ℕ) : ℕ :=
  let d := c.gates.foldl (fun (v : List ℕ) g =>
    v ++ [1 + (g.args.map (fun i => v.getD i 0)).foldl max 0]) (List.replicate (n + 2) 0)
  d.getD c.output 0

def Circuit.size (c : Circuit) : ℕ :=
  c.gates.length + (c.gates.map (fun g => g.args.length)).sum

def Computes (f : Bits → Bool) (n : ℕ) (c : Circuit) : Prop :=
  ∀ x : Bits, x.length = n → c.eval x = f x

/-- The integer part of log₂(n+1) changes the bound by at most a constant
factor for n ≥ 1. At length zero either constant is available at depth zero. -/
def InNC1 (f : Bits → Bool) : Prop :=
  ∃ M k b : ℕ, 1 ≤ M ∧ 1 ≤ k ∧ 1 ≤ b ∧ ∀ n : ℕ,
    ∃ c : Circuit, c.Valid n false ∧ c.size ≤ M * (n + 1) ^ k ∧
      c.depth n ≤ b * (n + 1).log2 ∧ Computes f n c

theorem main :
    ∃ f : Bits → Bool, InNC1 f ∧
      ∀ d k M : ℕ, 1 ≤ d → 1 ≤ k → 1 ≤ M →
        ∃ n : ℕ, ∀ c : Circuit, c.Valid n true → c.depth n ≤ d →
          Computes f n c → M * (n + 1) ^ k < c.size := by
  sorry

end OMA.S_tc0_vs_nc1
