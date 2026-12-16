module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Convert

/-!
# A counterexample to global injectivity in dimension three

Source: https://mathoverflow.net/questions/429122
The statement uses ordinary Cartesian partial derivatives, collected as columns.
The construction is independent of the one-dimensional statement in the catalog.
-/

public section
noncomputable section
namespace MO429122
def P (z : ℂ) := z^3 - 3*z

/- At least one of the three roots is below the parabola. Otherwise the
imaginary parts sum to zero while the sum of squared real parts is at most
three, contradicting the second power sum. -/
open Polynomial in
theorem cover (w : ℂ) : ∃ z : ℂ, P z = w ∧ z.im < z.re^2 - 1 := by
  let p : ℂ[X] := X^3 - C 3 * X - C w
  have hp : p.degree = 3 := by unfold p; compute_degree!
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (by rw [hp]; norm_num)
  have h : P a = w := by
    simpa [p, IsRoot.def, P, sub_eq_zero] using ha
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (12 - 3*a^2) (by decide : 0 < 2)
  let b := (-a+d)/2
  let c := (-a-d)/2
  have hb : P b = w := by
    rw [← h]; unfold P b
    linear_combination (d-3*a)/8 * hd
  have hc : P c = w := by
    rw [← h]; unfold P c
    linear_combination (-d-3*a)/8 * hd
  have hs : a+b+c = 0 := by unfold b c; ring
  have ht : a^2+b^2+c^2 = 6 := by unfold b c; linear_combination hd / 2
  have hi := congrArg Complex.im hs
  have hr := congrArg Complex.re ht
  simp [pow_two] at hi hr
  by_contra! bad
  nlinarith [bad a h, bad b hb, bad c hc, sq_nonneg a.im, sq_nonneg b.im, sq_nonneg c.im]

/-- Bounds for the two nontrivial components of each horizontal column. -/
theorem positive (u e c : ℝ) (he : 0 < e) (hc : 1 ≤ c) (hd : c ≤ 2) :
    let y := u^2 - 1 - e
    let a := 3*(u^2-y^2-1)
    let b := 6*u*y
    let d := 2*u-c*e
    let m := 200*((1+u^2)^3+3*c*e^3)
    0 < m + (a - b*d) ∧ 0 < m + (b + a*d) := by
  intro y a b d m
  let X := 1 + u^2 + e
  have hX : 1 ≤ X := by
    dsimp [X]
    nlinarith [sq_nonneg u]
  have hX0 : 0 ≤ X := by linarith
  have hX2 : X ≤ X^2 := by
    nlinarith only [mul_nonneg hX0 (sub_nonneg.mpr hX)]
  have hX3 : X^2 ≤ X^3 := by
    nlinarith only [mul_nonneg (sq_nonneg X) (sub_nonneg.mpr hX)]
  have hy : |y| ≤ X := by
    apply abs_le.mpr
    dsimp [y, X]
    constructor <;> nlinarith [sq_nonneg u]
  have hu : 2 * |u| ≤ 1 + u^2 := by
    rw [← sq_abs u]
    nlinarith only [sq_nonneg (|u| - 1)]
  have huX : |u| ≤ X := by
    have := abs_nonneg u
    dsimp [X]
    linarith
  have hy2 : y^2 ≤ X^2 := by
    rw [← sq_abs y]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have ha : |a| ≤ 6*X^2 := by
    apply abs_le.mpr
    have hbase : 1 + u^2 ≤ X := by
      dsimp [X]
      linarith
    dsimp [a]
    constructor <;> nlinarith only [hy2, hX2, hbase, sq_nonneg u, sq_nonneg y]
  have hb : |b| ≤ 6*X^2 := by
    dsimp [b]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    have hprod := mul_le_mul huX hy (abs_nonneg y) hX0
    nlinarith only [hprod]
  have hdX : |d| ≤ 2*X := by
    calc
      |d| = |2*u + -(c*e)| := by dsimp [d]; ring_nf
      _ ≤ |2*u| + |-(c*e)| := abs_add_le _ _
      _ = 2*|u| + c*e := by
        have hce : 0 ≤ c*e := mul_nonneg (by linarith) he.le
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_neg, abs_of_nonneg hce]
      _ ≤ 2*X := by
        have hce := mul_le_mul_of_nonneg_right hd he.le
        dsimp [X]
        nlinarith only [hu, hce, sq_nonneg u]
  have had : |a*d| ≤ 12*X^3 := by
    rw [abs_mul]
    have hprod := mul_le_mul ha hdX (abs_nonneg d) (by positivity : 0 ≤ 6*X^2)
    nlinarith only [hprod]
  have hbd : |b*d| ≤ 12*X^3 := by
    rw [abs_mul]
    have hprod := mul_le_mul hb hdX (abs_nonneg d) (by positivity : 0 ≤ 6*X^2)
    nlinarith only [hprod]
  have hcube : X^3 ≤ 4*((1+u^2)^3 + e^3) := by
    have hid : 4*((1+u^2)^3 + e^3) - X^3 = 3*X*((1+u^2)-e)^2 := by
      dsimp [X]
      ring
    have hnonneg : 0 ≤ 3*X*((1+u^2)-e)^2 := by positivity
    linarith only [hid, hnonneg]
  have hm : 18*X^3 < m := by
    have hce : e^3 ≤ c*e^3 := by
      simpa using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ e^3)
    have hbase : 0 < (1+u^2)^3 := by positivity
    have he3 : 0 ≤ e^3 := by positivity
    dsimp [m]
    linarith only [hcube, hce, hbase, he3]
  have hal := neg_abs_le a
  have hbl := neg_abs_le b
  have hbdU := le_abs_self (b*d)
  have hadL := neg_abs_le (a*d)
  constructor <;> linarith only [hm, hX3, ha, hb, had, hbd, hal, hbl, hbdU, hadL]

abbrev Space := ℝ × ℝ × ℝ

def Y (u v : ℝ) := u^2 - 1 - Real.exp v
def R (u y : ℝ) := u^3 - 3*u*y^2 - 3*u
def Ipart (u y : ℝ) := 3*u^2*y - y^3 - 3*y
/-- Its partial derivatives in both input directions dominate those of the cubic. -/
def shift (u v : ℝ) := 200*(u + u^3 + 3/5*u^5 + 1/7*u^7 + (Real.exp v)^3)

def G (u v t : ℝ) : Space :=
  (t + shift u v + R u (Y u v), t + shift u v + Ipart u (Y u v), t + shift u v)

def F (p : Space) := G (p.1+p.2.1) (p.1+2*p.2.1) p.2.2

theorem coords (u v t : ℝ) : F (2*u-v, v-u, t) = G u v t := by
  simp only [F]
  rw [show 2*u-v+(v-u) = u by ring, show 2*u-v+2*(v-u) = v by ring]

theorem onto : Function.Surjective F := by
  rintro ⟨r,s,t⟩
  obtain ⟨z, hz, hy⟩ := cover ⟨r-t,s-t⟩
  let u := z.re
  let v := Real.log (z.re^2 - 1 - z.im)
  have he : Y u v = z.im := by
    unfold Y u v
    rw [Real.exp_log (by linarith : 0 < z.re^2 - 1 - z.im)]
    ring
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [P, pow_succ] at hr hi
  refine ⟨(2*u-v, v-u, t-shift u v), ?_⟩
  rw [coords]
  simp only [G, he, sub_add_cancel, Prod.mk.injEq, R, Ipart, u]
  constructor
  · linarith
  · exact ⟨by linarith, trivial⟩

theorem collision (u : ℝ) (hu : u^2 = 3) :
    F (2*u-Real.log 2, Real.log 2-u, -shift u (Real.log 2)) = (0,0,0) := by
  rw [coords]
  have h : Y u (Real.log 2) = 0 := by
    unfold Y
    rw [hu, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num
  simp [G, h, R, Ipart, pow_succ u 2, hu]

theorem fails : ¬ Function.Injective F := by
  intro hi
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have e := hi ((collision _ hs).trans (collision (-Real.sqrt 3) (by rwa [neg_sq])).symm)
  have := congrArg Prod.fst e
  simp only at this
  nlinarith

def A (u v : ℝ) := 3*(u^2-(Y u v)^2-1)
def B (u v : ℝ) := 6*u*Y u v
def D (u v c : ℝ) := 2*u-c*Real.exp v
def M (u v c : ℝ) := 200*((1+u^2)^3+3*c*(Real.exp v)^3)
def column (u v c : ℝ) : Space :=
  (M u v c + (A u v - B u v * D u v c),
   M u v c + (B u v + A u v * D u v c), M u v c)

theorem along {u v : ℝ → ℝ} {x c : ℝ} (t : ℝ)
    (hu : HasDerivAt u 1 x) (hv : HasDerivAt v c x) :
    HasDerivAt (fun s => G (u s) (v s) t) (column (u x) (v x) c) x := by
  have hy : HasDerivAt (fun s => Y (u s) (v s)) (D (u x) (v x) c) x := by
    convert ((hu.pow 2).sub_const 1).sub hv.exp using 1 <;> try rfl
    unfold D
    ring
  have hm : HasDerivAt (fun s => t + shift (u s) (v s)) (M (u x) (v x) c) x := by
    convert (((((hu.add (hu.pow 3)).add ((hu.pow 5).const_mul (3/5))).add
      ((hu.pow 7).const_mul (1/7))).add (hv.exp.pow 3)).const_mul 200).const_add t using 1 <;> try rfl
    unfold M
    ring
  have hr : HasDerivAt (fun s => R (u s) (Y (u s) (v s)))
      (A (u x) (v x) - B (u x) (v x) * D (u x) (v x) c) x := by
    convert ((hu.pow 3).sub ((hu.const_mul 3).mul (hy.pow 2))).sub (hu.const_mul 3) using 1 <;> try rfl
    unfold A B
    simp only [Pi.pow_apply]
    ring
  have hi : HasDerivAt (fun s => Ipart (u s) (Y (u s) (v s)))
      (B (u x) (v x) + A (u x) (v x) * D (u x) (v x) c) x := by
    convert ((((hu.pow 2).const_mul 3).mul hy).sub (hy.pow 3)).sub (hy.const_mul 3) using 1 <;> try rfl
    unfold A B
    simp only [Pi.pow_apply]
    ring
  exact (hm.add hr).prodMk ((hm.add hi).prodMk hm)

def matrixOfCols (a b c : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a.1, b.1, c.1; a.2.1, b.2.1, c.2.1; a.2.2, b.2.2, c.2.2]

/-- The three columns are the partial derivatives in Cartesian coordinates. -/
def jac (f : Space → Space) (p : Space) :=
  matrixOfCols (deriv (fun x => f (x,p.2.1,p.2.2)) p.1)
    (deriv (fun y => f (p.1,y,p.2.2)) p.2.1)
    (deriv (fun t => f (p.1,p.2.1,t)) p.2.2)

theorem jac_eq (x y t : ℝ) :
    jac F (x,y,t) = matrixOfCols (column (x+y) (x+2*y) 1)
      (column (x+y) (x+2*y) 2) (1,1,1) := by
  have hx := along t ((hasDerivAt_id' x).add_const y) ((hasDerivAt_id' x).add_const (2*y))
  have hv : HasDerivAt (fun s : ℝ => x+2*s) 2 y := by
    simpa using ((hasDerivAt_id' y).const_mul 2).const_add x
  have hy := along t ((hasDerivAt_id' y).const_add x) hv
  have ht := (hasDerivAt_id' t).add_const (shift (x+y) (x+2*y))
  have h3 : HasDerivAt (fun s => F (x,y,s)) (1,1,1) t :=
    (ht.add_const (R (x+y) (Y (x+y) (x+2*y)))).prodMk
      ((ht.add_const (Ipart (x+y) (Y (x+y) (x+2*y)))).prodMk ht)
  unfold jac
  exact congrArg₂ (fun a b => matrixOfCols a b _) hx.deriv hy.deriv |>.trans
    (congrArg (matrixOfCols _ _) h3.deriv)

theorem nonsingular (u v : ℝ) :
    (matrixOfCols (column u v 1) (column u v 2) (1,1,1)).det ≠ 0 := by
  have he := Real.exp_pos v
  have hn : (A u v)^2 + (B u v)^2 ≠ 0 := by
    intro h
    have ha : A u v = 0 := by nlinarith [sq_nonneg (B u v)]
    have hb : B u v = 0 := by nlinarith [sq_nonneg (A u v)]
    unfold A at ha
    unfold B at hb
    rcases mul_eq_zero.mp hb with hz | hz
    · have : u = 0 := by linarith
      rw [this] at ha
      nlinarith [sq_nonneg (Y 0 v)]
    · rw [hz] at ha
      unfold Y at hz
      nlinarith
  have hdet : (matrixOfCols (column u v 1) (column u v 2) (1,1,1)).det =
      -(Real.exp v) * ((A u v)^2 + (B u v)^2) := by
    simp [Matrix.det_fin_three, matrixOfCols, column, D]
    ring
  rw [hdet]
  exact mul_ne_zero (neg_ne_zero.mpr he.ne') hn

theorem entries (u v : ℝ) (i j : Fin 3) :
    0 < matrixOfCols (column u v 1) (column u v 2) (1,1,1) i j := by
  have h (c : ℝ) (hc : 1 ≤ c) (hd : c ≤ 2) :
      0 < (column u v c).1 ∧ 0 < (column u v c).2.1 ∧ 0 < (column u v c).2.2 := by
    obtain ⟨hr, hi⟩ := positive u _ c (Real.exp_pos v) hc hd
    refine ⟨hr, hi, ?_⟩
    change 0 < M u v c
    unfold M
    have : 0 < c := by linarith
    positivity
  obtain ⟨a,b,c⟩ := h 1 le_rfl (by norm_num)
  obtain ⟨d,e,f⟩ := h 2 (by norm_num) le_rfl
  fin_cases i <;> fin_cases j <;> simp [matrixOfCols, a,b,c,d,e,f]

/-- A negative answer to MathOverflow 429122, in dimension three. -/
theorem counterexample : ∃ f : Space → Space, ContDiff ℝ 1 f ∧ Function.Surjective f ∧
    (∀ p i j, 0 < jac f p i j) ∧ (∀ p, (jac f p).det ≠ 0) ∧ ¬ Function.Injective f := by
  refine ⟨F, ?_, onto, ?_, ?_, fails⟩
  · unfold F G shift R Ipart Y
    fun_prop
  · rintro ⟨x,y,t⟩ i j
    rw [jac_eq]
    exact entries _ _ _ _
  · rintro ⟨x,y,t⟩
    rw [jac_eq]
    exact nonsingular _ _

#print axioms counterexample

end MO429122
