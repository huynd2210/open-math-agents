import OMAReductions.R_wpc_prouhet_tarry_escott_R1

/-!
# Recover two missing integers on each side by rational interpolation

Credit: @huynd2210

For cores X and Y, let d i be the excess of the i-th power sum of Y over X.
If x,y complete X and a,b complete Y, the first four d's give the first
four nonconstant coefficients u,v,w,t of
  24 (1-xz)(1-yz) / ((1-az)(1-bz)).
The determinant D = u*w - v^2 is -576 times the cross-difference product.
Thus disjointness makes the reconstruction nonsingular even with repeated
elements on one side. Two linear equations fix a+b and a*b, then two more
fix x+y and x*y. There is no search over completions once the cores are fixed.

The higher moments are checked on the cores by a fourth-order recurrence.
The converse below proves that these criteria lose no ideal solutions.
-/

namespace OMA.R_wpc_prouhet_tarry_escott_R1_H2_R2

open OMA.S_wpc_prouhet_tarry_escott

lemma third_coeff {u v w t S P : ℤ}
    (hn : u*w - v^2 ≠ 0)
    (hs : (u*w - v^2)*S = u*t - v*w)
    (hp : (u*w - v^2)*P = v*t - w^2) :
    w = S*v - P*u := by
  apply mul_left_cancel₀ hn
  linear_combination -v * hs + u * hp

lemma first_three (d e f x y a b : ℤ)
    (h₁ : x+y = a+b+d)
    (h₂ : 24*(x*y) = 24*(a*b) + 12*(d^2-e) - (a+b)*(-24*d))
    (h₃ : 4*(-d^3+3*d*e-2*f) = (a+b)*(12*(d^2-e)) - (a*b)*(-24*d)) :
    d = x+y-a-b ∧ e = x^2+y^2-a^2-b^2 ∧ f = x^3+y^3-a^3-b^3 := by
  have hd : d = x+y-a-b := by linear_combination -h₁
  subst d
  have he : e = x^2+y^2-a^2-b^2 := by
    apply mul_left_cancel₀ (show (12:ℤ) ≠ 0 by decide)
    linear_combination h₂
  subst e
  refine ⟨rfl,rfl,?_⟩
  apply mul_left_cancel₀ (show (8:ℤ) ≠ 0 by decide)
  linear_combination -h₃

lemma recurrence (x y a b : ℤ) (i : ℕ) :
    let m := fun n : ℕ => x^n+y^n-a^n-b^n
    m (i+4) = (x+y+a+b)*m (i+3) - (x*y+(x+y)*(a+b)+a*b)*m (i+2)
      + (x*y*(a+b)+a*b*(x+y))*m (i+1) - x*y*a*b*m i := by
  dsimp only
  simp only [pow_add]
  ring

lemma determinant_relations (u v w t S P : ℤ)
    (hw : w = S*v-P*u) (ht : t = S*w-P*v) :
    (u*w-v^2)*S = u*t-v*w ∧ (u*w-v^2)*P = v*t-w^2 := by
  rw [ht, hw]
  constructor <;> ring

set_option maxHeartbeats 800000 in
lemma reconstruction (x y a b : ℤ) (d : ℕ → ℤ)
    (hn : (x-a)*(x-b)*(y-a)*(y-b) ≠ 0)
    (hm : ∀ i : ℕ, i ≤ 4 → d i = x^i+y^i-a^i-b^i) :
    let u := -24*d 1
    let v := 12*((d 1)^2-d 2)
    let w := 4*(-(d 1)^3+3*d 1*d 2-2*d 3)
    let t := (d 1)^4-6*(d 1)^2*d 2+3*(d 2)^2+8*d 1*d 3-6*d 4
    let D := u*w-v^2
    D ≠ 0 ∧ D*(a+b) = u*t-v*w ∧ D*(a*b) = v*t-w^2 ∧
      x+y = a+b+d 1 ∧ 24*(x*y) = 24*(a*b)+v-(a+b)*u := by
  rw [hm 1 (by decide),hm 2 (by decide),hm 3 (by decide),hm 4 (by decide)]
  intro u v w t D
  have hw : w = (a+b)*v-(a*b)*u := by unfold w v u; ring
  have ht : t = (a+b)*w-(a*b)*v := by unfold t w v; ring
  have hD : D = -576*((x-a)*(x-b)*(y-a)*(y-b)) := by unfold D w v u; ring
  obtain ⟨hs,hp⟩ := determinant_relations u v w t (a+b) (a*b) hw ht
  refine ⟨hD.symm ▸ mul_ne_zero (by decide : (-576:ℤ) ≠ 0) hn,hs,hp,?_,?_⟩
  · ring
  · unfold v u
    ring

lemma extract_two_disjoint (A B : Multiset ℤ) (k : ℕ) (hk : 1 ≤ k)
    (hA : A.card = k+1) (hB : B.card = k+1) (hD : Disjoint A B) :
    ∃ X Y : Multiset ℤ, ∃ x y a b : ℤ,
      A = x ::ₘ y ::ₘ X ∧ B = a ::ₘ b ::ₘ Y ∧
        X.card = k-1 ∧ Y.card = k-1 ∧ (x-a)*(x-b)*(y-a)*(y-b) ≠ 0 := by
  have peel (S : Multiset ℤ) (hS : S.card = k+1) :
      ∃ T : Multiset ℤ, ∃ u v : ℤ, S = u ::ₘ v ::ₘ T ∧ T.card = k-1 := by
    obtain ⟨u,hu⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < S.card by omega)
    obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hu
    rw [Multiset.card_cons] at hS
    obtain ⟨v,hv⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < R.card by omega)
    obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem hv
    rw [Multiset.card_cons] at hS
    exact ⟨T,u,v,rfl,by omega⟩
  obtain ⟨X,x,y,rfl,hX⟩ := peel A hA
  obtain ⟨Y,a,b,rfl,hY⟩ := peel B hB
  have cross {u v : ℤ} (hu : u ∈ x ::ₘ y ::ₘ X)
      (hv : v ∈ a ::ₘ b ::ₘ Y) : u - v ≠ 0 :=
    sub_ne_zero.mpr (fun h => Multiset.disjoint_left.mp hD hu (h.symm ▸ hv))
  have hx : x ∈ x ::ₘ y ::ₘ X := by simp
  have hy : y ∈ x ::ₘ y ::ₘ X := by simp
  have ha : a ∈ a ::ₘ b ::ₘ Y := by simp
  have hb : b ∈ a ::ₘ b ::ₘ Y := by simp
  exact ⟨X,Y,x,y,a,b,rfl,rfl,hX,hY,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (cross hx ha) (cross hx hb))
      (cross hy ha)) (cross hy hb)⟩

lemma complete (k : ℕ) (hk : 4 ≤ k) (h :
    ∃ X Y : Multiset ℤ, X.card = k-1 ∧ Y.card = k-1 ∧
    let d := fun i : ℕ => (Y.map (fun q => q^i)).sum - (X.map (fun q => q^i)).sum
    let u := -24*d 1
    let v := 12*((d 1)^2-d 2)
    let w := 4*(-(d 1)^3+3*d 1*d 2-2*d 3)
    let t := (d 1)^4-6*(d 1)^2*d 2+3*(d 2)^2+8*d 1*d 3-6*d 4
    let D := u*w-v^2
    ∃ x y a b : ℤ, Disjoint (x ::ₘ y ::ₘ X) (a ::ₘ b ::ₘ Y) ∧
      (D ≠ 0 ∧ D*(a+b) = u*t-v*w ∧ D*(a*b) = v*t-w^2 ∧
      x+y = a+b+d 1 ∧ 24*(x*y) = 24*(a*b)+v-(a+b)*u) ∧
      ∀ i : ℕ, i+4 ≤ k →
        d (i+4) = (x+y+a+b)*d (i+3) - (x*y+(x+y)*(a+b)+a*b)*d (i+2)
          + (x*y*(a+b)+a*b*(x+y))*d (i+1) - x*y*a*b*d i) : ∃ A B : Multiset ℤ, IsIdealSolution k A B := by
  obtain ⟨X,Y,hX,hY,x,y,a,b,hD,⟨hn,hs,hp,h₁,h₂⟩,hr⟩ := h
  let d := fun i : ℕ => (Y.map (fun q => q^i)).sum - (X.map (fun q => q^i)).sum
  have hw := third_coeff hn hs hp
  obtain ⟨e₁,e₂,e₃⟩ := first_three (d 1) (d 2) (d 3) x y a b h₁ h₂ hw
  have eq (n : ℕ) (hnk : n ≤ k) : d n = x^n+y^n-a^n-b^n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp [d, hX, hY]
      | 1 => simpa only [pow_one] using e₁
      | 2 => exact e₂
      | 3 => exact e₃
      | i+4 =>
        change d (i+4) = _
        refine (hr i hnk).trans ?_
        have hrec := recurrence x y a b i
        dsimp only at hrec
        rw [← ih (i+3) (by omega) (by omega), ← ih (i+2) (by omega) (by omega),
          ← ih (i+1) (by omega) (by omega), ← ih i (by omega) (by omega)] at hrec
        exact hrec.symm
  refine ⟨x ::ₘ y ::ₘ X,a ::ₘ b ::ₘ Y,?_,?_,hD,?_⟩
  · simp only [Multiset.card_cons]; omega
  · simp only [Multiset.card_cons]; omega
  · intro i hi
    have e := eq i (Finset.mem_Icc.mp hi).2
    unfold d at e
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linear_combination -e

lemma recover (k : ℕ) (hk : 4 ≤ k)
    (h : ∃ A B : Multiset ℤ, IsIdealSolution k A B) :
    ∃ X Y : Multiset ℤ, X.card = k-1 ∧ Y.card = k-1 ∧
    let d := fun i : ℕ => (Y.map (fun q => q^i)).sum - (X.map (fun q => q^i)).sum
    let u := -24*d 1
    let v := 12*((d 1)^2-d 2)
    let w := 4*(-(d 1)^3+3*d 1*d 2-2*d 3)
    let t := (d 1)^4-6*(d 1)^2*d 2+3*(d 2)^2+8*d 1*d 3-6*d 4
    let D := u*w-v^2
    ∃ x y a b : ℤ, Disjoint (x ::ₘ y ::ₘ X) (a ::ₘ b ::ₘ Y) ∧
      (D ≠ 0 ∧ D*(a+b) = u*t-v*w ∧ D*(a*b) = v*t-w^2 ∧
      x+y = a+b+d 1 ∧ 24*(x*y) = 24*(a*b)+v-(a+b)*u) ∧
      ∀ i : ℕ, i+4 ≤ k →
        d (i+4) = (x+y+a+b)*d (i+3) - (x*y+(x+y)*(a+b)+a*b)*d (i+2)
          + (x*y*(a+b)+a*b*(x+y))*d (i+1) - x*y*a*b*d i := by
  obtain ⟨A,B,hA,hB,hD,hm⟩ := h
  obtain ⟨X,Y,x,y,a,b,rfl,rfl,hX,hY,hn⟩ :=
    extract_two_disjoint A B k (by omega) hA hB hD
  let d := fun i : ℕ => (Y.map (fun q => q^i)).sum - (X.map (fun q => q^i)).sum
  have eq (n : ℕ) (hnk : n ≤ k) : d n = x^n+y^n-a^n-b^n := by
    by_cases hz : n = 0
    · subst n
      simp [d, hX, hY]
    have e := hm n (Finset.mem_Icc.mpr ⟨by omega,hnk⟩)
    simp only [Multiset.map_cons, Multiset.sum_cons] at e
    unfold d
    linear_combination -e
  refine ⟨X,Y,hX,hY,x,y,a,b,hD,reconstruction x y a b d hn
    (fun n h => eq n (h.trans hk)),?_⟩
  intro i hi
  have hrec := recurrence x y a b i
  dsimp only at hrec
  rw [← eq (i+4) hi, ← eq (i+3) (by omega), ← eq (i+2) (by omega),
    ← eq (i+1) (by omega), ← eq i (by omega)] at hrec
  exact hrec

/-- Find two nine-element cores passing the reconstruction test. -/
def H1 : Prop :=
  let k := 10
  ∃ X Y : Multiset ℤ, X.card = k-1 ∧ Y.card = k-1 ∧
    let d := fun i : ℕ => (Y.map (fun q => q^i)).sum - (X.map (fun q => q^i)).sum
    let u := -24*d 1
    let v := 12*((d 1)^2-d 2)
    let w := 4*(-(d 1)^3+3*d 1*d 2-2*d 3)
    let t := (d 1)^4-6*(d 1)^2*d 2+3*(d 2)^2+8*d 1*d 3-6*d 4
    let D := u*w-v^2
    ∃ x y a b : ℤ, Disjoint (x ::ₘ y ::ₘ X) (a ::ₘ b ::ₘ Y) ∧
      (D ≠ 0 ∧ D*(a+b) = u*t-v*w ∧ D*(a*b) = v*t-w^2 ∧
      x+y = a+b+d 1 ∧ 24*(x*y) = 24*(a*b)+v-(a+b)*u) ∧
      ∀ i : ℕ, i+4 ≤ k →
        d (i+4) = (x+y+a+b)*d (i+3) - (x*y+(x+y)*(a+b)+a*b)*d (i+2)
          + (x*y*(a+b)+a*b*(x+y))*d (i+1) - x*y*a*b*d i

/-- For each larger missing degree, find cores passing the same test. -/
def H2 : Prop :=
  ∀ k : ℕ, 12 ≤ k →
    ∃ X Y : Multiset ℤ, X.card = k-1 ∧ Y.card = k-1 ∧
    let d := fun i : ℕ => (Y.map (fun q => q^i)).sum - (X.map (fun q => q^i)).sum
    let u := -24*d 1
    let v := 12*((d 1)^2-d 2)
    let w := 4*(-(d 1)^3+3*d 1*d 2-2*d 3)
    let t := (d 1)^4-6*(d 1)^2*d 2+3*(d 2)^2+8*d 1*d 3-6*d 4
    let D := u*w-v^2
    ∃ x y a b : ℤ, Disjoint (x ::ₘ y ::ₘ X) (a ::ₘ b ::ₘ Y) ∧
      (D ≠ 0 ∧ D*(a+b) = u*t-v*w ∧ D*(a*b) = v*t-w^2 ∧
      x+y = a+b+d 1 ∧ 24*(x*y) = 24*(a*b)+v-(a+b)*u) ∧
      ∀ i : ℕ, i+4 ≤ k →
        d (i+4) = (x+y+a+b)*d (i+3) - (x*y+(x+y)*(a+b)+a*b)*d (i+2)
          + (x*y*(a+b)+a*b*(x+y))*d (i+1) - x*y*a*b*d i

theorem necessary (h : OMA.R_wpc_prouhet_tarry_escott_R1.H2) : H1 ∧ H2 :=
  ⟨recover 10 (by decide) (h 10 (Or.inl rfl)),
   fun k hk => recover k (by omega) (h k (Or.inr hk))⟩

theorem main : H1 → H2 → OMA.R_wpc_prouhet_tarry_escott_R1.H2 := by
  intro h₁ h₂ k hk
  rcases hk with rfl | hk
  · exact complete 10 (by decide) h₁
  · exact complete k (by omega) (h₂ k hk)

end OMA.R_wpc_prouhet_tarry_escott_R1_H2_R2
