import OMAStatements.S_oeis_a011541
import Mathlib

/-!
# Attainment and record criteria for taxicab numbers
Source: https://oeis.org/A011541
Credit: @huynd2210

For attainment we adapt Fermat's construction as presented in Hardy and
Wright, An Introduction to the Theory of Numbers, fifth edition,
Theorem 412, pp. 333–334. We work over the naturals throughout the
construction. A ratio of at least 6L leaves a ratio of at least L after
the two transformations. The new smaller summand increases strictly
after accounting for the common scale. This lets us insert one fresh
representation at each induction step.

The remaining tests involve only record values of the representation
count. In particular a jump over a count would by itself refute strict
growth of the number of distinct prime factors.
-/

namespace OMA.R_oeis_a011541_R1
open OMA.S_oeis_a011541 Finset

lemma sum_to_difference (x y : ℕ) (h : y^3 ≤ x^3) :
    (x*(x^3+2*y^3))^3 = (y*(2*x^3+y^3))^3 + (x^3-y^3)^3*(x^3+y^3) := by
  zify [h]
  ring

lemma difference_to_sum (X Y : ℕ) (h : 2*Y^3 ≤ X^3) :
    (X*(X^3-2*Y^3))^3 + (Y*(2*X^3-Y^3))^3 + (X^3+Y^3)^3*Y^3 =
      (X^3+Y^3)^3*X^3 := by
  have hh : Y^3 ≤ 2*X^3 := by omega
  zify [h,hh]
  ring

lemma transform (x y L : ℕ) (hy : 0 < y) (hl : 1 ≤ L) (hx : 6*L*y ≤ x) :
    ∃ D A B : ℕ, 0 < D ∧ D*y < B ∧ L*B ≤ A ∧
      A^3+B^3 = D^3*(x^3+y^3) := by
  let X := x*(x^3+2*y^3)
  let Y := y*(2*x^3+y^3)
  let d := x^3-y^3
  let e := X^3+Y^3
  have hly : y ≤ L*y := Nat.le_mul_of_pos_left y hl
  have hxy : y < x := by rw [mul_assoc] at hx; omega
  have hxy3 : y^3 < x^3 := Nat.pow_lt_pow_left hxy (by decide)
  have hd : 0 < d := Nat.sub_pos_of_lt hxy3
  have hY : d*y < Y := by
    rw [mul_comm d]
    exact Nat.mul_lt_mul_of_pos_left (show d < 2*x^3+y^3 by dsimp [d]; omega) hy
  have hr : 3*L*Y ≤ X := by
    calc
      _ = 3*L*y*(2*x^3+y^3) := by unfold Y; ring
      _ ≤ 3*L*y*(2*(x^3+2*y^3)) := Nat.mul_le_mul_left _ (by omega)
      _ = 6*L*y*(x^3+2*y^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hx
  have h3 : 3*Y ≤ X := by
    have := Nat.le_mul_of_pos_left Y hl
    rw [mul_assoc] at hr
    omega
  have hpow : 27*Y^3 ≤ X^3 := by
    have ht := Nat.pow_le_pow_left h3 3
    rw [mul_pow] at ht
    exact ht
  have hYpos : 0 < Y := by omega
  have hY3 := pow_pos hYpos 3
  have he : 0 < e := by dsimp [e]; omega
  refine ⟨d*e, X*(X^3-2*Y^3), Y*(2*X^3-Y^3), Nat.mul_pos hd he, ?_, ?_, ?_⟩
  · rw [mul_right_comm d e y]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hY he)
      (Nat.mul_le_mul_left Y (show e ≤ 2*X^3-Y^3 by dsimp [e]; omega))
  · calc
      _ ≤ L*(Y*(3*(X^3-2*Y^3))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 3*L*Y*(X^3-2*Y^3) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hr
  · have h1 : X^3 = Y^3 + d^3*(x^3+y^3) := sum_to_difference x y hxy3.le
    have h2 := difference_to_sum X Y (by omega)
    suffices heq : (X*(X^3-2*Y^3))^3 + (Y*(2*X^3-Y^3))^3 + e^3*Y^3 =
        (d*e)^3*(x^3+y^3) + e^3*Y^3 from Nat.add_right_cancel heq
    calc
      _ = e^3*X^3 := h2
      _ = e^3*(Y^3+d^3*(x^3+y^3)) := congrArg (e^3 * ·) h1
      _ = _ := by ring

/-- An integer version of the construction. All pairs in the result
are ordered with the smaller entry first. -/
lemma family (n x y : ℕ) (hy : 0 < y) (hx : 6^n*y ≤ x) :
    ∃ d : ℕ, 0 < d ∧ ∃ S : Finset (ℕ × ℕ), S.card = n+1 ∧
      ∀ p ∈ S, d*y ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1^3+p.2^3 = d^3*(x^3+y^3) := by
  induction n generalizing x y with
  | zero =>
    simp only [pow_zero, one_mul] at hx
    refine ⟨1,by decide,{(y,x)},card_singleton _,?_⟩
    intro p hp
    obtain rfl := mem_singleton.mp hp
    simp [hx,add_comm]
  | succ n ih =>
    rw [pow_succ'] at hx
    obtain ⟨D,A,B,hD,hB,hA,he⟩ := transform x y (6^n) hy
      (Nat.one_le_pow _ _ (by decide)) hx
    have hB0 : 0 < B := by omega
    obtain ⟨d,hd,S,hS,hp⟩ := ih A B hB0 hA
    have hs : d*D*y < d*B := by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hB hd
    have hf : (d*D*y,d*D*x) ∉ S := fun h => hs.not_ge (hp _ h).1
    refine ⟨d*D,Nat.mul_pos hd hD,insert (d*D*y,d*D*x) S,?_,?_⟩
    · rw [card_insert_of_notMem hf,hS]
    · intro p h
      rcases mem_insert.mp h with rfl|hs'
      · have hyx : y ≤ x :=
          (Nat.le_mul_of_pos_left y (Nat.mul_pos (by decide) (pow_pos (by decide) _))).trans hx
        exact ⟨le_rfl, Nat.mul_le_mul_left _ hyx, by dsimp; ring⟩
      · obtain ⟨hlo,hord,hsum⟩ := hp p hs'
        exact ⟨hs.le.trans hlo,hord,by rw [hsum,he]; ring⟩

lemma enough (n : ℕ) : ∃ m : ℕ, 0 < m ∧ n ≤ reps m := by
  obtain ⟨d,hd,S,hS,hp⟩ := family n (6^n) 1 (by decide) (by simp)
  let m := d^3*((6^n)^3+1^3)
  have hc : ∀ t : ℕ, t ≤ t^3 := fun t => Nat.le_self_pow (by decide) t
  have hm : 0 < m := Nat.mul_pos (pow_pos hd _) (by simp)
  refine ⟨m,hm,?_⟩
  unfold reps
  apply le_trans (show n ≤ S.card by omega)
  apply card_le_card
  intro p h
  obtain ⟨hp1,hp2,hp3⟩ := hp p h
  change p.1^3+p.2^3 = m at hp3
  have hle : p.2 ≤ m := (hc p.2).trans (by omega)
  rw [mul_one] at hp1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    mem_Icc.mpr ⟨by omega,hle⟩⟩,hp2,hp3⟩

lemma attained (n : ℕ) : 0 < Ta n ∧ n ≤ reps (Ta n) :=
  Nat.sInf_mem (show {m : ℕ | 0 < m ∧ n ≤ reps m}.Nonempty from enough n)

lemma first {n m : ℕ} (hm : 0 < m) (h : n ≤ reps m) : Ta n ≤ m :=
  Nat.sInf_le (s := {u : ℕ | 0 < u ∧ n ≤ reps u}) (show 0 < m ∧ n ≤ reps m from ⟨hm,h⟩)

/-- No positive integer sets a representation record by a jump of
two or more. This is a question purely about sums of cubes. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → 2 ≤ reps m →
    ∃ k : ℕ, 0 < k ∧ k < m ∧ reps m ≤ reps k + 1

/-- Compare the prime supports of distinct positive records. -/
def H2 : Prop := ∀ x y : ℕ, 0 < x → x < y → 0 < reps x →
    (∀ k : ℕ, 0 < k → k < x → reps k < reps x) →
    (∀ k : ℕ, 0 < k → k < y → reps k < reps y) →
    x.primeFactors.card < y.primeFactors.card

/-- An upper bound requiring just one positive record at a time. -/
def H3 : Prop := ∀ x : ℕ, 0 < x → 0 < reps x →
    (∀ k : ℕ, 0 < k → k < x → reps k < reps x) →
    x.primeFactors.card ≤ 2 * reps x

lemma record (n k : ℕ) (hk : 0 < k) (h : k < Ta n) : reps k < n :=
  lt_of_not_ge fun hn => h.not_ge (first hk hn)

lemma record_eq (m : ℕ) (hm : 0 < m)
    (h : ∀ k : ℕ, 0 < k → k < m → reps k < reps m) :
    Ta (reps m) = m := by
  refine le_antisymm (first hm le_rfl) (le_of_not_gt fun he => ?_)
  exact ((h _ (attained _).1 he).not_ge (attained _).2)

lemma exact_count (h : H1) (n : ℕ) (hn : 1 ≤ n) : reps (Ta n) = n := by
  have ha := attained n
  by_contra he
  obtain ⟨k,hk,hlt,hle⟩ := h (Ta n) ha.1 (by omega)
  have := record n k hk hlt
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a011541.main := by
  intro h₁ h₂ h₃ n hn
  have he := exact_count h₁ n hn
  have hlt : Ta n < Ta (n+1) := by
    refine lt_of_le_of_ne (first (attained _).1 (Nat.le_succ n |>.trans (attained _).2)) ?_
    intro e
    rw [e] at he
    have := (attained (n+1)).2
    omega
  have hr (m k : ℕ) (hk : 0 < k) (hl : k < Ta m) : reps k < reps (Ta m) :=
    (record _ _ hk hl).trans_le (attained m).2
  have hpos : 0 < reps (Ta n) := by omega
  refine ⟨h₂ _ _ (attained n).1 hlt hpos (hr n) (hr (n+1)), ?_⟩
  simpa only [he] using h₃ _ (attained n).1 hpos (hr n)

theorem necessary (h : ∀ n : ℕ, 1 ≤ n →
    (Ta n).primeFactors.card < (Ta (n+1)).primeFactors.card ∧
    (Ta n).primeFactors.card ≤ 2*n) : H1 ∧ H2 ∧ H3 := by
  have inc (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
      (Ta i).primeFactors.card < (Ta j).primeFactors.card := by
    induction j, hij using Nat.le_induction with
    | base => exact (h i hi).1
    | succ j hj ih => exact ih.trans (h j (by omega)).1
  refine ⟨?_,?_,?_⟩
  · intro m hm hr
    let i := reps m-1
    have hi : 1 ≤ i := by dsimp [i]; omega
    have his : i+1 = reps m := by dsimp [i]; omega
    have hle : Ta (i+1) ≤ m := first hm his.le
    have hne : Ta i ≠ Ta (i+1) := by
      intro e
      have hh := (h i hi).1
      rw [e] at hh
      exact lt_irrefl _ hh
    have hle' : Ta i ≤ Ta (i+1) :=
      first (attained _).1 ((Nat.le_succ i).trans (attained _).2)
    exact ⟨Ta i,(attained i).1,(lt_of_le_of_ne hle' hne).trans_le hle,
      by have := (attained i).2; omega⟩
  · intro x y hx hxy hr hs ht
    have e := inc _ _ hr (ht x hx hxy)
    rwa [record_eq x hx hs, record_eq y (hx.trans hxy) ht] at e
  · intro x hx hr hs
    have e := (h _ hr).2
    rwa [record_eq x hx hs] at e

/-- A representation with smaller entry x and difference t has
sum of entries s = 2*x+t. -/
lemma sum_data {x y m : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hm : x^3+y^3=m) :
    x+y ∣ m ∧ m < (x+y)^3 ∧ (x+y)^3 ≤ 4*m ∧
    4*m = (x+y)*((x+y)^2+3*(y-x)^2) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [← hm,Nat.add_sub_cancel_left]
  refine ⟨⟨t^2+x*(x+t),by ring⟩, ?_, ?_, by ring⟩
  · have e : 0 < 3*x*(x+t)*(x+(x+t)) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hx) (by omega)) (by omega)
    linarith only [e]
  · have e := Nat.zero_le (3*(x+(x+t))*t^2)
    linarith only [e]

/-- Count by divisors in a short interval, with the parity and square
tests that recover each pair. The formula includes the diagonal t=0. -/
theorem divisor_formula (m : ℕ) :
    reps m = (m.divisors.filter fun s => m < s^3 ∧ s^3 ≤ 4*m ∧
      ∃ t ∈ range s, s%2 = t%2 ∧ 4*m = s*(s^2+3*t^2)).card := by
  unfold reps
  refine card_bij (fun p _ => p.1+p.2) ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    simp only [mem_filter,mem_product,mem_Icc] at h
    obtain ⟨⟨⟨hx,hxm⟩,_⟩,hxy,he⟩ := h
    obtain ⟨hd,hlo,hhi,hf⟩ := sum_data hx hxy he
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,by omega⟩,hlo,hhi,
      y-x,mem_range.mpr (by omega),by omega,hf⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ g hs
    simp only [mem_filter,mem_product,mem_Icc] at h g
    change x+y=u+v at hs
    have e := (sum_data h.1.1.1 h.2.1 h.2.2).2.2.2
    have f := (sum_data g.1.1.1 g.2.1 g.2.2).2.2.2
    rw [← hs] at f
    have he := Nat.eq_of_mul_eq_mul_left (show 0 < x+y by omega) (e.symm.trans f)
    have ht : y-x = v-u := by nlinarith
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro s hs
    obtain ⟨_,_,_,t,ht,hpar,he⟩ := mem_filter.mp hs
    rw [mem_range] at ht
    let x := (s-t)/2
    let y := (s+t)/2
    have hx : 0 < x := by dsimp [x]; omega
    have hxy : x ≤ y := by dsimp [x,y]; omega
    have hsum : x+y = s := by dsimp [x,y]; omega
    have hdiff : y-x = t := by dsimp [x,y]; omega
    have hf := (sum_data hx hxy rfl).2.2.2
    rw [hsum,hdiff] at hf
    have heq : x^3+y^3=m := by omega
    have hle : y ≤ m := (Nat.le_self_pow (by decide : 3 ≠ 0) y).trans (by omega)
    refine ⟨(x,y),?_,hsum⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hx,hxy.trans hle⟩,
      mem_Icc.mpr ⟨hx.trans_le hxy,hle⟩⟩,hxy,heq⟩

end OMA.R_oeis_a011541_R1
