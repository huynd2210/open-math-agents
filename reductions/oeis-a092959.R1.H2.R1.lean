import OMAReductions.R_oeis_a092959_R1
import Mathlib

/-!
# Prime powers in products of arithmetic progressions one below a square
Source: https://oeis.org/A092959
Credit: @huynd2210

If p is odd, p−1 divides n and 2 is a nonsquare modulo p, every solution
forces the full p-part of n! into one of the factors y−1 and y+1. For 2,
the only possible escape at even length is n and d both 2 modulo 4 with
a odd. At length eight this leaves at most eight classes for y modulo
64*9*5 = 2880. No bound on a or d is assumed. The converse theorem
necessary shows the two sieved searches lose no solutions.
-/

open Finset
namespace OMA.R_oeis_a092959_R1_H2_R1

lemma coprime_progression (n a d m : ℕ) (hm : 0 < m)
    (hc : Nat.Coprime d m) (hf : m ∣ n.factorial) :
    m ∣ ∏ i ∈ range n, (a + i*d) := by
  let : NeZero m := ⟨hm.ne'⟩
  let b := ((a : ZMod m) * (d : ZMod m)⁻¹).val
  have hb : (b : ZMod m) * d = a := by
    dsimp [b]
    rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (d : ZMod m),
      ZMod.coe_mul_inv_eq_one d hc, mul_one]
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr
    (hf.trans (Nat.factorial_dvd_ascFactorial b n))
  rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod] at h
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_prod]
  calc
    _ = ∏ i ∈ range n, (((b+i : ℕ) : ZMod m) * d) := by
      refine prod_congr rfl fun i _ => ?_
      push_cast
      rw [add_mul, hb]
    _ = 0 := by rw [prod_mul_distrib, h, zero_mul]

lemma power_progression (n a d p : ℕ) (hn : 0 < n) (hp : p.Prime)
    (ha : p ∣ d → p ∣ a) :
    p ^ padicValNat p n.factorial ∣ ∏ i ∈ range n, (a + i*d) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hd : p ∣ d
  · have hh : (∏ _i ∈ range n, p) ∣ ∏ i ∈ range n, (a + i*d) :=
      prod_dvd_prod_of_dvd _ _ fun i _ => dvd_add (ha hd) (dvd_mul_of_dvd_right hd i)
    rw [prod_const, card_range] at hh
    exact (pow_dvd_pow p (padicValNat_factorial_lt_of_ne_zero p hn.ne').le).trans hh
  · exact coprime_progression _ _ _ _ (pow_pos hp.pos _)
      ((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right _) pow_padicValNat_dvd

/-- A prime for which the n-th powers of units are all 1 and 2 is
not a square cannot be avoided by taking a step divisible by p. -/
lemma obstruction {n a d y p : ℕ} (hp : p.Prime) (hn : p - 1 ∣ n)
    (ht : ∀ z : ZMod p, z^2 ≠ 2)
    (hs : (∏ i ∈ range n, (a + i*d)) + 1 = y * y) (hd : p ∣ d) : p ∣ a := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra ha
  have hd0 := (ZMod.natCast_eq_zero_iff d p).mpr hd
  have ha0 : (a : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a p).mp ha
  have hh := congrArg (Nat.cast : ℕ → ZMod p) hs
  have he : (a : ZMod p)^n = 1 := by
    obtain ⟨k, hk⟩ := hn
    rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one ha0, one_pow]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_prod, Nat.cast_mul, hd0,
    mul_zero, add_zero, prod_const, card_range, he] at hh
  exact ht y (by rw [sq, ← hh]; norm_num)

/-- A prime power divides just one of the two neighboring factors
when the prime is odd and the exponent is positive. -/
lemma signed_power {n a d y p : ℕ} (hn : 0 < n) (hp : p.Prime) (ho : 2 < p)
    (hc : p - 1 ∣ n) (ht : ∀ z : ZMod p, z^2 ≠ 2)
    (hs : (∏ i ∈ range n, (a + i*d)) + 1 = y * y) :
    p ^ padicValNat p n.factorial ∣ y-1 ∨
    p ^ padicValNat p n.factorial ∣ y+1 := by
  have hy : 1 ≤ y := by by_contra! h; interval_cases y; simp at hs
  have he : (y-1)*(y+1) = ∏ i ∈ range n, (a + i*d) := by
    have h := Nat.sub_add_cancel hy
    nlinarith
  have hh := power_progression n a d p hn hp (obstruction hp hc ht hs)
  rw [← he] at hh
  by_cases h : p ∣ y-1
  · have hn' : ¬ p ∣ y+1 := by
      intro h'
      have h2 := Nat.dvd_sub h' h
      rw [show y+1-(y-1) = 2 by omega] at h2
      exact (not_le_of_gt ho) (Nat.le_of_dvd (by decide) h2)
    exact Or.inl (hp.prime.pow_dvd_of_dvd_mul_right _ hn' hh)
  · exact Or.inr (hp.prime.pow_dvd_of_dvd_mul_left _ h hh)

lemma four_block (a d k : ℕ) (ha : ¬ 2 ∣ a) (hd : 2 ∣ d) :
    (∏ i ∈ range (4*k), ((a + i*d : ℕ) : ZMod 4)) = 1 := by
  obtain ⟨b, hb⟩ : ∃ b, a = 2*b+1 := ⟨a/2, by omega⟩
  obtain ⟨c, hc⟩ := hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, prod_range_add, ih, one_mul, prod_range_succ, prod_range_succ,
      prod_range_succ, prod_range_succ, prod_range_zero, one_mul, hb, hc]
    have aux : ∀ u v : ZMod 4,
        u*(u+2*v)*(u+2*(2*v))*(u+3*(2*v)) = u^4 := by decide
    have hu : ∀ w : ZMod 4, (2*w+1)^4 = 1 := by decide
    push_cast
    have hz : (4 : ZMod 4) = 0 := by decide
    simp only [hz, zero_mul, zero_add, one_mul, add_zero, aux, hu]

lemma two_progression {n a d y : ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (hs : (∏ i ∈ range n, (a + i*d)) + 1 = y * y) :
    (n % 4 = 2 ∧ d % 4 = 2 ∧ a % 2 = 1) ∨
    2 ^ padicValNat 2 n.factorial ∣ ∏ i ∈ range n, (a + i*d) := by
  by_cases hh : 2 ∣ d ∧ ¬ 2 ∣ a
  · left
    obtain ⟨hd,ha⟩ := hh
    have H : (∏ i ∈ range n, ((a + i*d : ℕ) : ZMod 4)) ≠ 1 := by
      intro h
      have hy := congrArg (Nat.cast : ℕ → ZMod 4) hs
      rw [Nat.cast_add, Nat.cast_prod, h, Nat.cast_one, Nat.cast_mul] at hy
      exact (show ∀ x : ZMod 4, 1 + 1 ≠ x*x by decide) y hy
    have h4 : ¬ 4 ∣ n := by
      rintro ⟨k, rfl⟩
      exact H (four_block a d k ha hd)
    have h4d : ¬ 4 ∣ d := by
      intro h
      have hd0 := (ZMod.natCast_eq_zero_iff d 4).mpr h
      obtain ⟨b,hb⟩ : ∃ b, a = 2*b+1 := ⟨a/2, by omega⟩
      have ha2 : (a : ZMod 4)^2 = 1 := by
        rw [hb, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
        exact (show ∀ w : ZMod 4, (2*w+1)^2 = 1 by decide) b
      apply H
      obtain ⟨k,hk⟩ := he
      simp only [Nat.cast_add, Nat.cast_mul, hd0, mul_zero, add_zero, prod_const,
        card_range, hk, pow_mul, ha2, one_pow]
    omega
  · exact Or.inr (power_progression n a d 2 hn Nat.prime_two (fun h => by by_contra h'; exact hh ⟨h,h'⟩))

/-- The factor 2 has to be shared, but all remaining twos are on one side. -/
lemma two_split {x e : ℕ} (h : 2^e ∣ x*(x+2)) :
    2^(e-1) ∣ x ∨ 2^(e-1) ∣ x+2 := by
  cases e with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one]
    by_cases h2 : 2 ∣ x
    · obtain ⟨b, rfl⟩ := h2
      have hh : 2^k ∣ b*(2*b+2) := by
        apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
        rw [← mul_assoc 2 b, ← pow_succ']
        exact h
      by_cases hb : 2 ∣ b
      · left
        have h' : 2^k ∣ (2*b)*(b+1) := by
          rwa [show 2*b*(b+1) = b*(2*b+2) by ring]
        exact Nat.prime_two.prime.pow_dvd_of_dvd_mul_right _ (by omega) h'
      · exact Or.inr (Nat.prime_two.prime.pow_dvd_of_dvd_mul_left _ hb hh)
    · exact Or.inr (Nat.prime_two.prime.pow_dvd_of_dvd_mul_left _ h2
        ((pow_dvd_pow 2 k.le_succ).trans h))

/-- For lengths divisible by four we can sieve simultaneously by 2, 3 and 5. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → 4 ∣ n →
  ∃ a d x : ℕ, 0 < a ∧ 0 < d ∧
    (2^(padicValNat 2 n.factorial - 1) ∣ x ∨ 2^(padicValNat 2 n.factorial - 1) ∣ x+2) ∧
    (3^padicValNat 3 n.factorial ∣ x ∨ 3^padicValNat 3 n.factorial ∣ x+2) ∧
    (5^padicValNat 5 n.factorial ∣ x ∨ 5^padicValNat 5 n.factorial ∣ x+2) ∧
    (∏ i ∈ range n, (a + i*d)) = x*(x+2)

/-- The other even lengths permit one additional case at 2. -/
def H2 : Prop := ∀ n : ℕ, 10 ≤ n → n % 4 = 2 →
  ∃ a d x : ℕ, 0 < a ∧ 0 < d ∧
    ((d % 4 = 2 ∧ a % 2 = 1) ∨
      2^(padicValNat 2 n.factorial - 1) ∣ x ∨ 2^(padicValNat 2 n.factorial - 1) ∣ x+2) ∧
    (3^padicValNat 3 n.factorial ∣ x ∨ 3^padicValNat 3 n.factorial ∣ x+2) ∧
    (∏ i ∈ range n, (a + i*d)) = x*(x+2)

lemma sieve {n a d y : ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (hs : (∏ i ∈ range n, (a + i*d)) + 1 = y*y) :
    ∃ x : ℕ, (∏ i ∈ range n, (a + i*d)) = x*(x+2) ∧
      ((n % 4 = 2 ∧ d % 4 = 2 ∧ a % 2 = 1) ∨
        2^(padicValNat 2 n.factorial - 1) ∣ x ∨ 2^(padicValNat 2 n.factorial - 1) ∣ x+2) ∧
      (3^padicValNat 3 n.factorial ∣ x ∨ 3^padicValNat 3 n.factorial ∣ x+2) ∧
      (4 ∣ n → 5^padicValNat 5 n.factorial ∣ x ∨ 5^padicValNat 5 n.factorial ∣ x+2) := by
  have hy : 1 ≤ y := by by_contra! h; interval_cases y; simp at hs
  have heq : (∏ i ∈ range n, (a + i*d)) = (y-1)*(y-1+2) := by
    have := Nat.sub_add_cancel hy
    nlinarith
  refine ⟨y-1, heq, ?_, ?_, ?_⟩
  · rcases two_progression hn he hs with h|h
    · exact Or.inl h
    · rw [heq] at h
      exact Or.inr (two_split h)
  · rw [show y-1+2 = y+1 by omega]
    exact signed_power hn Nat.prime_three (by decide) he (by decide) hs
  · intro h4
    rw [show y-1+2 = y+1 by omega]
    exact signed_power hn (by decide : Nat.Prime 5) (by decide) h4 (by decide) hs

set_option maxHeartbeats 600000 in
/-- Explicit residue list for the first undecided even length. -/
theorem eight_classes {a d y : ℕ}
    (hs : (∏ i ∈ range 8, (a + i*d)) + 1 = y*y) :
    y % 2880 ∈ ({1,449,1151,1279,1601,1729,2431,2879} : Finset ℕ) := by
  obtain ⟨x,hx,h2,h3,h5⟩ := sieve (by decide : 0 < 8) (by decide) hs
  have hy : y = x+1 := by nlinarith
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2' : 7 ≤ padicValNat 2 (Nat.factorial 8) :=
    (padicValNat_dvd_iff_le (by decide : Nat.factorial 8 ≠ 0)).mp (by decide)
  have h3' : 2 ≤ padicValNat 3 (Nat.factorial 8) :=
    (padicValNat_dvd_iff_le (by decide : Nat.factorial 8 ≠ 0)).mp (by decide)
  have h5' : 1 ≤ padicValNat 5 (Nat.factorial 8) :=
    (padicValNat_dvd_iff_le (by decide : Nat.factorial 8 ≠ 0)).mp (by decide)
  have h64 : 64 ∣ x ∨ 64 ∣ x+2 := by
    have e : 64 ∣ 2^(padicValNat 2 (Nat.factorial 8)-1) :=
      pow_dvd_pow 2 (show 6 ≤ padicValNat 2 (Nat.factorial 8)-1 by omega)
    exact (h2.resolve_left (by rintro ⟨h,_⟩; omega)).imp e.trans e.trans
  have h9 : 9 ∣ x ∨ 9 ∣ x+2 := h3.imp (pow_dvd_pow 3 h3').trans (pow_dvd_pow 3 h3').trans
  have h5x : 5 ∣ x ∨ 5 ∣ x+2 := (h5 (by decide)).imp
    (pow_dvd_pow 5 h5').trans (pow_dvd_pow 5 h5').trans
  have c2 : y % 64 = 1 ∨ y % 64 = 63 := by clear * - hy h64; omega
  have c3 : y % 9 = 1 ∨ y % 9 = 8 := by clear * - hy h9; omega
  have c5 : y % 5 = 1 ∨ y % 5 = 4 := by clear * - hy h5x; omega
  have lift (r : ℕ) (hr : r < 2880) (e2 : y % 64 = r % 64)
      (e3 : y % 9 = r % 9) (e5 : y % 5 = r % 5) : y % 2880 = r := by
    have e : y ≡ r [MOD 2880] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 45)).mp
        ⟨e2, (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 5)).mp ⟨e3,e5⟩⟩
    exact Eq.trans e (Nat.mod_eq_of_lt hr)
  rcases c2 with e|e <;> rcases c3 with f|f <;> rcases c5 with g|g
  · rw [lift 1 (by decide) e f g]; decide
  · rw [lift 1729 (by decide) e f g]; decide
  · rw [lift 1601 (by decide) e f g]; decide
  · rw [lift 449 (by decide) e f g]; decide
  · rw [lift 2431 (by decide) e f g]; decide
  · rw [lift 1279 (by decide) e f g]; decide
  · rw [lift 1151 (by decide) e f g]; decide
  · rw [lift 2879 (by decide) e f g]; decide

theorem necessary (h : OMA.R_oeis_a092959_R1.H2) : H1 ∧ H2 := by
  have hw (n : ℕ) (hn : 8 ≤ n) (he : 2 ∣ n) :
      ∃ a d y : ℕ, 0 < a ∧ 0 < d ∧ (∏ i ∈ range n, (a + i*d)) + 1 = y*y := by
    obtain ⟨a,d,ha,hd,y,hy⟩ := h (n/2-1)
    rw [show 2*(n/2-1)+2 = n by omega] at hy
    exact ⟨a,d,y,ha,hd,hy⟩
  constructor
  · intro n hn h4
    have he : 2 ∣ n := by omega
    obtain ⟨a,d,y,ha,hd,hy⟩ := hw n hn he
    obtain ⟨x,hx,h2,h3,h5⟩ := sieve (by omega) he hy
    exact ⟨a,d,x,ha,hd,h2.resolve_left (by rintro ⟨h,_⟩; omega),h3,h5 h4,hx⟩
  · intro n hn h4
    have he : 2 ∣ n := by omega
    obtain ⟨a,d,y,ha,hd,hy⟩ := hw n (by omega) he
    obtain ⟨x,hx,h2,h3,_⟩ := sieve (by omega) he hy
    exact ⟨a,d,x,ha,hd,h2.imp_left And.right,h3,hx⟩

theorem main : H1 → H2 → OMA.R_oeis_a092959_R1.H2 := by
  intro h1 h2 k
  by_cases hk : k < 3
  · interval_cases k
    · exact ⟨1,2,by decide,by decide,2,by decide⟩
    · exact ⟨1,1,by decide,by decide,5,by decide⟩
    · exact ⟨2,1,by decide,by decide,71,by decide⟩
  by_cases h : 4 ∣ 2*k+2
  · obtain ⟨a,d,x,ha,hd,_,_,_,hx⟩ := h1 (2*k+2) (by omega) h
    exact ⟨a,d,ha,hd,x+1,by rw [hx]; ring⟩
  · obtain ⟨a,d,x,ha,hd,_,_,hx⟩ := h2 (2*k+2) (by omega) (by omega)
    exact ⟨a,d,ha,hd,x+1,by rw [hx]; ring⟩

end OMA.R_oeis_a092959_R1_H2_R1
