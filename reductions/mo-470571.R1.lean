import OMAStatements.S_mo_470571
import Mathlib

/-!
# A uniform lower bound for J on binary arguments
Source: https://mathoverflow.net/questions/470571
Credit: @huynd2210

For K = 2^L and L ≥ 4, write K = Lq+r. Put a = 2^r, b = 2^(L-r),
so ab = K. Dividing q by b shows that aq modulo K+1 avoids 0, 1
and −1. A first-order expansion of K^q modulo (K+1)^2 then yields
a lower bound for J(K+1), without any primality assumptions.
-/

namespace OMA.R_mo_470571_R1
open OMA.S_mo_470571

lemma centered_residue (a b q K : ℕ) (ha : 1 ≤ a) (hb : 2 ≤ b) (hk : b*a=K)
    (hq : 4 ≤ q) (hsmall : 4*q ≤ K) (hne : q ≠ b) :
    ∃ e : ℕ, 2 ≤ e ∧ e+2 ≤ K+1 ∧ q*a ≡ e [MOD K+1] := by
  let c := q/b
  let d := q%b
  have he : b*c+d=q := Nat.div_add_mod q b
  have hd : d < b := Nat.mod_lt q (by omega)
  have hc : 4*c ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    rw [hk]
    nlinarith
  have hk' : 2*a ≤ K := by rw [← hk]; exact Nat.mul_le_mul_right _ hb
  have hm : q*a+c = (K+1)*c+d*a := by
    rw [← he, ← hk]
    ring
  by_cases hz : d = 0
  · have hc2 : 2 ≤ c := by
      by_contra! h
      rcases (show c = 0 ∨ c = 1 by omega) with e|e
      · rw [e,mul_zero] at he; omega
      · rw [e,mul_one] at he; omega
    refine ⟨K+1-c,by omega,by omega,?_⟩
    apply Nat.ModEq.add_right_cancel' c
    rw [hm,hz,zero_mul,add_zero,Nat.sub_add_cancel (by omega : c ≤ K+1)]
    exact (dvd_mul_right (K+1) c).modEq_zero_nat.trans (dvd_refl _).modEq_zero_nat.symm
  · have hlow : c+2 ≤ d*a := by
      by_cases h : a = 1
      · have : c = 0 := by omega
        rw [this,mul_zero] at he
        rw [h,mul_one]
        omega
      · have hh := Nat.mul_le_mul_right a (show 1 ≤ d by omega)
        omega
    have hu : d*a+a ≤ K := by
      rw [← hk,← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hd
    refine ⟨d*a-c, by omega, by omega, ?_⟩
    apply Nat.ModEq.add_right_cancel' c
    rw [hm,Nat.sub_add_cancel (by omega : c ≤ d*a)]
    exact Nat.ModEq.modulus_mul_add

lemma binary_parameters (L : ℕ) (hL : 4 ≤ L) :
    ∃ q a e : ℕ, 0 < a ∧ 2*a ≤ 2^L ∧ 2 ≤ e ∧ e+2 ≤ 2^L+1 ∧
      2^(2^L) = (2^L)^q * a ∧ q*a ≡ e [MOD 2^L+1] := by
  let K : ℕ := 2^L
  let q := K/L
  let r := K%L
  let a : ℕ := 2^r
  let b : ℕ := 2^(L-r)
  have hr : r < L := Nat.mod_lt K (by omega)
  have hk : L*q+r=K := Nat.div_add_mod K L
  have hK : L*L ≤ K := by
    unfold K
    clear hr hk
    induction L, hL using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ]
      nlinarith
  have hq : L ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr hK
  have hb : 2 ≤ b := by
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L-r by omega))
  have ha : 0 < a := pow_pos (by decide) _
  have hab : b*a = K := by
    unfold a b K
    rw [← pow_add,Nat.sub_add_cancel hr.le]
  have hne : q ≠ b := by
    intro he
    have hdiv : q ∣ K := ⟨a,by rw [he,hab]⟩
    rw [← hk] at hdiv
    have hd : q ∣ r := (Nat.dvd_add_right (dvd_mul_left q L)).mp hdiv
    have hr0 : r = 0 := by
      by_contra h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
      omega
    have ha1 : a = 1 := by unfold a; rw [hr0,pow_zero]
    rw [ha1,mul_one,← he] at hab
    nlinarith
  obtain ⟨e,he,hu,hm⟩ := centered_residue a b q K ha hb hab (by omega)
    (by nlinarith) hne
  refine ⟨q,a,e,ha,(Nat.mul_le_mul_right a hb).trans hab.le,he,hu,?_,hm⟩
  rw [← pow_mul, show a = 2^r from rfl, ← pow_add, hk]

lemma linear_power {R : Type} [CommRing R] (z : R) (hz : z^2=0) (q : ℕ) :
    (z-1)^q = 1 - q*z ∨ (z-1)^q = q*z - 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,Nat.cast_succ]
    rcases ih with h|h
    · right
      rw [h]
      linear_combination -(q : R) * hz
    · left
      rw [h]
      linear_combination (q : R) * hz

lemma binary_expand (K q a e : ℕ) (hw : q*a ≡ e [MOD K+1]) :
    K^q*a + e*(K+1) ≡ a [MOD (K+1)^2] ∨
    K^q*a + a ≡ e*(K+1) [MOD (K+1)^2] := by
  let z : ZMod ((K+1)^2) := ↑(K+1 : ℕ)
  have hz : z^2 = 0 := by
    unfold z
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hk : (K : ZMod ((K+1)^2)) = z-1 := by
    unfold z; rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hw.mul_right' (K+1))
  rw [← sq] at he
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at he
  change (q : ZMod ((K+1)^2)) * a * z = e * z at he
  rcases linear_power z hz q with h|h
  · left
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_mul,hk,h]
    change (1 - (q : ZMod ((K+1)^2))*z)*a + e*z = a
    rw [← he]
    ring
  · right
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_mul,hk,h]
    change ((q : ZMod ((K+1)^2))*z - 1)*a + a = e*z
    rw [← he]
    ring

lemma binary_bound (L : ℕ) (hL : 4 ≤ L) :
    3*2^L < 2 * J (2^L+1) := by
  obtain ⟨q,a,e,ha,hA,he,hE,hp,hw⟩ := binary_parameters L hL
  let K : ℕ := 2^L
  let C := J (K+1) + 1
  have hc : C ≡ 2^K [MOD (K+1)^2] := by
    unfold C J
    rw [Nat.add_sub_cancel]
    have h := (Nat.mod_modEq (2^K-1) ((K+1)^2)).add_right 1
    rwa [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))] at h
  change 2^K = K^q*a at hp
  change 2*a ≤ K at hA
  change e+2 ≤ K+1 at hE
  change 3*K < 2 * J (K+1)
  by_contra! hsmall
  have hC : 2*C ≤ 3*K+2 := by dsimp [C]; omega
  have hlo : 2*(K+1) ≤ e*(K+1) := Nat.mul_le_mul_right _ he
  have hhi : C + e*(K+1) < (K+1)^2 := by
    nlinarith [Nat.mul_le_mul_right (K+1) hE]
  rw [hp] at hc
  rcases binary_expand K q a e hw with h | h
  · have h' := (hc.add_right (e*(K+1))).trans h
    have := h'.eq_of_lt_of_lt hhi (by omega)
    omega
  · have h' := (hc.add_right a).trans h
    have := h'.eq_of_lt_of_lt (by omega) (by omega)
    omega

lemma binary_case (n : ℕ) (hn : 2 ≤ n) (h : ∃ k : ℕ, n=2^k) :
    J (n^2+1) < J (n^4+1) := by
  obtain ⟨k, rfl⟩ := h
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
  have he := binary_bound (k*4) (by omega)
  rw [pow_mul] at he
  have hi : J ((2^k)^2+1) < ((2^k)^2+1)^2 :=
    Nat.mod_lt _ (pow_pos (Nat.succ_pos _) _)
  have ht : 4 ≤ (2^k)^2 := Nat.pow_le_pow_left hn 2
  have hu : 2*((2^k)^2+1)^2 ≤ 3*(2^k)^4+2 := by
    nlinarith [Nat.mul_le_mul_right ((2^k)^2) ht]
  omega

/-- Only powers with a nontrivial odd part remain. The first
obstruction is a lift of 1, including the Wieferich prime case. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → (¬ ∃ k : ℕ, n = 2^k) →
    ¬ 2^(n^4) ≡ 1 [MOD (n^4+1)^2]

/-- A lift by one modulus is dangerous only for large lower residues. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → (¬ ∃ k : ℕ, n = 2^k) →
    n^4+1 ≤ J (n^2+1) → ¬ 2^(n^4) ≡ (n^4+1)+1 [MOD (n^4+1)^2]

/-- A nonzero remainder modulo n^4+1 can arise only in the composite case. -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → (¬ ∃ k : ℕ, n = 2^k) →
    ¬ Nat.Prime (n^4+1) → ∀ r : ℕ, r ≤ J (n^2+1) → ¬ (n^4+1) ∣ r →
    ¬ 2^(n^4) ≡ r+1 [MOD (n^4+1)^2]

lemma lift_J (k : ℕ) : 2^k ≡ J (k+1)+1 [MOD (k+1)^2] := by
  unfold J
  rw [Nat.add_sub_cancel]
  have h := (Nat.mod_modEq (2^k-1) ((k+1)^2)).add_right 1
  rw [Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))] at h
  exact h.symm

lemma prime_dvd (k : ℕ) (hk : 2 ≤ k) (hp : Nat.Prime (k+1)) :
    k+1 ∣ J (k+1) := by
  have hc : Nat.Coprime 2 (k+1) := (hp.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)).symm
  have h := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  rw [Nat.add_sub_cancel] at h
  have e := (lift_J k).symm.of_dvd (show k+1 ∣ (k+1)^2 by rw [sq]; exact dvd_mul_right _ _)
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 (e.trans h))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_470571.main := by
  intro h₁ h₂ h₃ n hn he
  by_cases hb : ∃ k : ℕ, n=2^k
  · exact binary_case n hn hb
  by_contra! h
  have hi : J (n^2+1) < (n^2+1)^2 := Nat.mod_lt _ (pow_pos (Nat.succ_pos _) _)
  have hk : 2 ≤ n^4 := hn.trans (Nat.le_self_pow (by decide) _)
  have hh : (n^2+1)^2 ≤ 2*(n^4+1) := by nlinarith [Nat.mul_le_mul_right (n^2) (show 2 ≤ n^2 from hn.trans (Nat.le_self_pow (by decide) _))]
  have hl := lift_J (n^4)
  by_cases hd : n^4+1 ∣ J (n^4+1)
  · obtain ⟨t,ht⟩ := hd
    have ht2 : t < 2 := by
      by_contra! hge
      have := Nat.mul_le_mul_left (n^4+1) hge
      rw [mul_comm _ 2] at this
      omega
    rw [ht] at hl
    interval_cases t
    · exact h₁ n hn he hb (by simpa using hl)
    · exact h₂ n hn he hb (by rw [mul_one] at ht; omega) (by simpa using hl)
  · exact h₃ n hn he hb (fun hp => hd (prime_dvd _ hk hp)) _ h hd hl

/-- No strength is lost by separating the exceptional residues. -/
theorem necessary (h : ∀ n : ℕ, 2 ≤ n → Even n → J (n^2+1) < J (n^4+1)) :
    H1 ∧ H2 ∧ H3 := by
  have avoid (n : ℕ) (hn : 2 ≤ n) (he : Even n) (r : ℕ)
      (hr : r ≤ J (n^2+1)) (hmod : 2^(n^4) ≡ r+1 [MOD (n^4+1)^2]) : False := by
    have hu : J (n^4+1) < (n^4+1)^2 := Nat.mod_lt _ (pow_pos (Nat.succ_pos _) _)
    have hlt := h n hn he
    have hm := Nat.ModEq.add_right_cancel' 1 ((lift_J (n^4)).symm.trans hmod)
    have := hm.eq_of_lt_of_lt hu (by omega)
    omega
  exact ⟨fun n hn he _ hm => avoid n hn he 0 (Nat.zero_le _) hm,
    fun n hn he _ hr hm => avoid n hn he _ hr hm,
    fun n hn he _ _ r hr _ hm => avoid n hn he r hr hm⟩

end OMA.R_mo_470571_R1
