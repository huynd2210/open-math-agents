import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation

/-!
# Multiple context-free languages that are indexed

Source: https://lefttosolve.com/cs/p/mcfl-meets-indexed
Takao Yuyama, On the Kanazawa–Salvati Conjecture, https://arxiv.org/abs/2609.13871,
Definitions 2.1 and 2.2, Section 2.3.2 and Open Problem F.2(i).

Finite alphabets and nonterminal sets are numbered from zero. A variable
(i,j) refers to component j of the i-th body occurrence, so repeated uses of
the same nonterminal can supply independently derived tuples.
-/

namespace OMA.S_mcfl_meets_indexed

variable {t n : Nat}

/-- A rule with a finite ordered body and one template per output component.
The two summands distinguish terminals and variables. -/
structure Rule (t n : Nat) where
  head : Fin n
  branching : Nat
  child : Fin branching → Fin n
  output : List (List (Fin t ⊕ (Nat × Nat)))

/-- All variables in reading order, across component boundaries. -/
def Rule.vars (r : Rule t n) : List (Nat × Nat) :=
  r.output.flatten.filterMap fun x => match x with
    | .inl _ => none
    | .inr v => some v

structure Grammar (t n : Nat) where
  arity : Fin n → Nat
  start : Fin n
  rules : List (Rule t n)

/-- Ordinary multiple context-free rules may omit variables but cannot
duplicate a variable or refer to a nonexistent component. -/
def Grammar.Valid (g : Grammar t n) : Prop :=
  (∀ a, 0 < g.arity a) ∧ g.arity g.start = 1 ∧
  ∀ r ∈ g.rules, r.output.length = g.arity r.head ∧ r.vars.Nodup ∧
    ∀ v ∈ r.vars, ∃ i : Fin r.branching, v.1 = i.val ∧ v.2 < g.arity (r.child i)

/-- The projection onto each child must list every component once in order.
A crossing is an alternating subsequence of two distinct child labels. -/
def Grammar.Nested (g : Grammar t n) : Prop :=
  ∀ r ∈ g.rules,
    (∀ i : Fin r.branching,
      ((r.vars.filter fun v => v.1 == i.val).map Prod.snd) =
        List.range (g.arity (r.child i))) ∧
    ∀ i j : Nat, i ≠ j → ¬ List.Sublist [i, j, i, j] (r.vars.map Prod.fst)

/-- Simultaneous substitution into one output component. -/
def expand (env : Nat → Nat → List (Fin t)) (s : List (Fin t ⊕ (Nat × Nat))) :
    List (Fin t) :=
  s.flatMap fun x => match x with
    | .inl a => [a]
    | .inr v => env v.1 v.2

/-- Finite derivations. The premise for a rule with no children is empty.
Even an omitted component belongs to a fully derived child tuple. -/
inductive Derives (g : Grammar t n) : Fin n → List (List (Fin t)) → Prop where
  | applyRule (r : Rule t n) (hr : r ∈ g.rules) (env : Nat → Nat → List (Fin t))
      (children : ∀ i : Fin r.branching,
        Derives g (r.child i) ((List.range (g.arity (r.child i))).map (env i.val))) :
      Derives g r.head (r.output.map (expand env))

def Grammar.language (g : Grammar t n) : Set (List (Fin t)) :=
  {w | Derives g g.start [w]}

def WellNestedLanguage (L : Set (List (Fin t))) : Prop :=
  ∃ (size : Nat) (g : Grammar t size), g.Valid ∧ g.Nested ∧ g.language = L

/-- For indexed grammars we use the three production forms in
From Indexed Grammars to Generating Functions, https://arxiv.org/abs/1102.1779,
equation (3). A list of stack symbols has its top at the front. -/
inductive IndexedRule (t n f : Nat) where
  | plain (a : Fin n) (rhs : List (Fin t ⊕ Fin n))
  | push (a b : Fin n) (flag : Fin f)
  | pop (a : Fin n) (flag : Fin f) (rhs : List (Fin t ⊕ Fin n))

variable {f : Nat}

abbrev Form (t n f : Nat) := List (Fin t ⊕ (Fin n × List (Fin f)))

/-- Each new nonterminal receives a copy of the remaining stack. -/
def inheritStack (s : List (Fin f)) (rhs : List (Fin t ⊕ Fin n)) : Form t n f :=
  rhs.map fun x => match x with
    | .inl a => .inl a
    | .inr b => .inr (b, s)

/-- One production rewrites a single nonterminal within arbitrary contexts. -/
inductive Rewrite (rules : List (IndexedRule t n f)) : Form t n f → Form t n f → Prop where
  | plain (l r : Form t n f) (s : List (Fin f)) (a : Fin n) (rhs : List (Fin t ⊕ Fin n))
      (h : IndexedRule.plain a rhs ∈ rules) :
      Rewrite rules (l ++ [.inr (a, s)] ++ r) (l ++ inheritStack s rhs ++ r)
  | push (l r : Form t n f) (s : List (Fin f)) (a b : Fin n) (z : Fin f)
      (h : IndexedRule.push a b z ∈ rules) :
      Rewrite rules (l ++ [.inr (a, s)] ++ r) (l ++ [.inr (b, z :: s)] ++ r)
  | pop (l r : Form t n f) (s : List (Fin f)) (a : Fin n) (z : Fin f)
      (rhs : List (Fin t ⊕ Fin n)) (h : IndexedRule.pop a z rhs ∈ rules) :
      Rewrite rules (l ++ [.inr (a, z :: s)] ++ r) (l ++ inheritStack s rhs ++ r)

def IndexedLanguage (L : Set (List (Fin t))) : Prop :=
  ∃ (size flags : Nat) (start : Fin size) (rules : List (IndexedRule t size flags)),
    ∀ w, w ∈ L ↔ Relation.ReflTransGen (Rewrite rules)
      [.inr (start, [])] (w.map Sum.inl)

/-- The open direction of the equality in F.2(i), for every finite alphabet.
The two given grammars need only agree on their terminal language. -/
theorem main :
    ∀ (alphabet : Nat) (L : Set (List (Fin alphabet))),
      (∃ (size : Nat) (g : Grammar alphabet size), g.Valid ∧ g.language = L) →
      IndexedLanguage L → WellNestedLanguage L := by
  sorry

end OMA.S_mcfl_meets_indexed
