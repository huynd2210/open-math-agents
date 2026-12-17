import OMAStatements.S_mo_510034
import Mathlib

/-!
For primes p in (X, 2X] use the five numbers 2^(2^k p) + 1, 0 ≤ k ≤ 4.
Each is a sum of two 2-friable integers. For X ≥ 65537, any failure of
squarefreeness forces a base-two Wieferich prime of exact order modulo its square 2^(k+1) p.
These orders distinguish *all* the pairs (k,p) in the interval.
Consequently failure for every pair imposes a quantitative lower bound
on Wieferich primes, including those of unusually small order.

The hypotheses below are conjectural upper bounds on two disjoint ranges.
No prime counting asymptotics are needed in the reduction.
-/

namespace OMA.R_mo_510034_R1

open OMA.S_mo_510034 Finset
open scoped Classical

private theorem fermat_five {k : ℕ} (hk : k < 5) :
    (2^(2^k)+1 : ℕ) ≤ 65537 ∧ Squarefree (2^(2^k)+1 : ℕ) := by
  have h : (2^(2^k)+1 : ℕ).Prime := by
    interval_cases k <;> norm_num
  exact ⟨by interval_cases k <;> decide, (Nat.prime_iff.mp h).squarefree⟩

private theorem residue {q n : ℕ} (hd : q ∣ 2^n+1) : (2 : ZMod q)^n = -1 := by
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  exact eq_neg_of_add_eq_zero_left he

/-- An odd cofactor of 2^(k+1) p divides p. -/
private theorem full_order {q k p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 2 < q) (hs : ¬ q ∣ 2^(2^k)+1)
    (hd : q ∣ 2^(2^k*p)+1) : orderOf (2 : ZMod q) = 2^(k+1)*p := by
  let d := orderOf (2 : ZMod q)
  have he := residue hd
  have hh : d ∣ 2^(k+1)*p := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 2^(k+1)*p = 2^k*p*2 by ring, pow_mul, he]
    simp
  obtain ⟨t,ht⟩ := hh
  have ho : Odd t := by
    rw [Nat.odd_iff]
    by_contra ht'
    have hte : t = t/2*2 := by omega
    have hu : d ∣ 2^k*p := by
      refine ⟨t/2, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
      calc
        _ = 2^(k+1)*p := by ring
        _ = d*t := ht
        _ = _ := by
          conv => lhs; rw [hte]
          ring
    have he' : (2 : ZMod q)^(2^k*p) = 1 := orderOf_dvd_iff_pow_eq_one.mp hu
    have hz : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination he - he'
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hq) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have htp : t ∣ p :=
    (ho.coprime_two_right.pow_right (k+1)).dvd_of_dvd_mul_left
      (show t ∣ 2^(k+1)*p from ⟨d,ht.trans (Nat.mul_comm d t)⟩)
  rcases (Nat.dvd_prime hp).mp htp with h|h
  · rw [h, Nat.mul_one] at ht
    exact ht.symm
  · rw [h] at ht
    have hd' : d = 2^(k+1) := (Nat.eq_of_mul_eq_mul_right hp.pos ht).symm
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    have hj : (2 : ZMod q)^(2^(k+1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (show d ∣ 2^(k+1) from dvd_of_eq hd')
    rw [show 2^k*p = 2^(k+1)*u + 2^k by rw [hu]; ring, pow_add, pow_mul, hj,
      one_pow, one_mul] at he
    apply False.elim
    apply hs
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [he,neg_add_cancel]

/-- Every square prime divisor forces the specified order and, in
particular, satisfies the Wieferich congruence. -/
theorem obstruction {p k q : ℕ} (hp : p.Prime) (hb : 65537 < p) (hk : k < 5)
    (hq : q.Prime) (hd : q*q ∣ 2^(2^k*p)+1) :
    orderOf (2 : ZMod (q*q)) = 2^(k+1)*p ∧ (2 : ZMod (q*q))^(q-1) = 1 := by
  have hdq := dvd_trans (dvd_mul_right q q) hd
  have hn : q ≠ 2 := by
    intro he
    subst q
    have hu : 2 ∣ 2^(2^k*p) := dvd_pow_self 2 (by positivity)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right hu).mpr hdq)
  have hqp : q ≠ p := by
    intro he
    subst q
    let _ : Fact p.Prime := ⟨hp⟩
    have hu := residue hdq
    rw [pow_mul,ZMod.pow_card] at hu
    have hv : p ∣ 2^(2^k)+1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hu,neg_add_cancel]
    exact (Nat.not_dvd_of_pos_of_lt (by positivity)
      (lt_of_le_of_lt (fermat_five hk).1 hb)) hv
  have ht := hq.two_le
  have hlt : 2 < q*q := lt_of_lt_of_le (by omega : 2 < q)
    (Nat.le_mul_of_pos_right _ hq.pos)
  have he := full_order hp (by omega) hlt
    (Nat.squarefree_iff_prime_squarefree.mp (fermat_five hk).2 q hq) hd
  refine ⟨he, ?_⟩
  have hco : Nat.Coprime 2 (q*q) :=
    (hq.odd_of_ne_two hn).coprime_two_left.mul_right (hq.odd_of_ne_two hn).coprime_two_left
  have hto : orderOf (2 : ZMod (q*q)) ∣ Nat.totient (q*q) := by
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hco)
  rw [show Nat.totient (q*q) = q*(q-1) by
    simpa only [show (1:ℕ)+1 = 2 by rfl, pow_one, pow_two] using (Nat.totient_prime_pow_succ hq 1)] at hto
  have hc : Nat.Coprime (orderOf (2 : ZMod (q*q))) q := by
    rw [he]
    apply Nat.Coprime.symm
    rw [hq.coprime_iff_not_dvd]
    intro h
    rcases hq.dvd_mul.mp h with ha|ha
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < q)) (hq.dvd_of_dvd_pow ha)
    · rcases (Nat.dvd_prime hp).mp ha with hu|hu <;> omega
  exact orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left hto)

/-- The order uniquely recovers the odd prime and the scale. -/
theorem distinguish {k l p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp' : 2 < p) (he : 2^(k+1)*p = 2^(l+1)*r) :
    (k,p) = (l,r) := by
  have hd : p ∣ 2^(l+1)*r := by rw [← he]; exact dvd_mul_left p _
  have hpr : p ∣ r :=
    ((hp.odd_of_ne_two (by omega)).coprime_two_right.pow_right (l+1)).dvd_of_dvd_mul_left hd
  have h : p = r := (Nat.dvd_prime_two_le hr hp.two_le).mp hpr
  subst r
  have hh := Nat.eq_of_mul_eq_mul_right hp.pos he
  have hkl := (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).injective hh
  rw [show k = l by omega]

theorem quantitative (X : ℕ) (hX : 65537 ≤ X)
    (bad : ∀ k < 5, ∀ p : ℕ, X < p → p ≤ 2*X → p.Prime → ¬Squarefree (2^(2^k*p)+1 : ℕ)) :
    5*((Ioc X (2*X)).filter Nat.Prime).card ≤
      ((Icc 2 (X^2)).filter (fun q : ℕ =>
        q.Prime ∧ (2 : ZMod (q*q))^(q-1) = 1)).card +
      ((Ioc (X^2) (2^(32*X)+1)).filter (fun q : ℕ =>
        q.Prime ∧ (2 : ZMod (q*q))^(q-1) = 1 ∧ orderOf (2 : ZMod (q*q)) ≤ 64*X)).card := by
  let P := (Ioc X (2*X)).filter Nat.Prime
  let D := range 5 ×ˢ P
  let A := (Icc 2 (X^2)).filter (fun q : ℕ =>
    q.Prime ∧ (2 : ZMod (q*q))^(q-1) = 1)
  let B := (Ioc (X^2) (2^(32*X)+1)).filter (fun q : ℕ =>
    q.Prime ∧ (2 : ZMod (q*q))^(q-1) = 1 ∧ orderOf (2 : ZMod (q*q)) ≤ 64*X)
  have spec : ∀ u : ℕ × ℕ, u ∈ D →
      ∃ q : ℕ, q ∈ A ∪ B ∧ orderOf (2 : ZMod (q*q)) = 2^(u.1+1)*u.2 := by
    rintro ⟨k,p⟩ hu
    change (k,p) ∈ range 5 ×ˢ ((Ioc X (2*X)).filter Nat.Prime) at hu
    simp only [mem_product, mem_range, mem_filter, mem_Ioc] at hu
    obtain ⟨hk,⟨hl,hr⟩,hp⟩ := hu
    have hs := bad k hk p hl hr hp
    rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨q,hq,hd⟩ := hs
    obtain ⟨he,hw⟩ := obstruction hp (by omega) hk hq hd
    refine ⟨q,mem_union.mpr ?_,he⟩
    by_cases h : q ≤ X^2
    · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,h⟩,hq,hw⟩)
    have hkp : 2^k*p ≤ 32*X := by
      calc
        _ ≤ 2^4*(2*X) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hr
        _ = _ := by ring
    have hqle : q ≤ 2^(32*X)+1 :=
      (Nat.le_of_dvd (by positivity) (dvd_trans (dvd_mul_right q q) hd)).trans
        (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hkp) _)
    refine Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hqle⟩,hq,hw,?_⟩)
    rw [he,show 2^(k+1)*p = 2*(2^k*p) by ring]
    omega
  let f (u : ℕ × ℕ) : ℕ := if h : u ∈ D then (spec u h).choose else 0
  have good (u : ℕ × ℕ) (hu : u ∈ D) :
      f u ∈ A ∪ B ∧ orderOf (2 : ZMod (f u*f u)) = 2^(u.1+1)*u.2 := by
    have hfu : f u = (spec u hu).choose := dif_pos hu
    rw [hfu]
    exact (spec u hu).choose_spec
  have hinj : Set.InjOn f D := by
    rintro ⟨k,p⟩ hu ⟨l,r⟩ hv he
    have h₁ := (good _ hu).2
    have h₂ := (good _ hv).2
    rw [he] at h₁
    change (k,p) ∈ D at hu
    change (l,r) ∈ D at hv
    simp only [D,P,mem_product,mem_filter,mem_Ioc] at hu hv
    exact distinguish hu.2.2 hv.2.2 (by omega) (h₁.symm.trans h₂)
  have hc : D.card ≤ (A ∪ B).card :=
    card_le_card_of_injOn f (fun u hu => (good u hu).1) hinj
  simpa only [D,card_product,card_range] using hc.trans (card_union_le A B)

theorem two_summands (e : ℕ) : 2^e+1 ∈ SumsOfFriable 2 2 := by
  refine ⟨fun i => if i = 0 then 2^e else 1, ?_, ?_⟩
  · intro i
    change Friable 2 (if i = 0 then 2^e else 1)
    split
    · refine ⟨by positivity,fun p hp hd => ?_⟩
      exact Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd)
    · exact ⟨by decide,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  · simp [Fin.sum_univ_two]

/-- An eventual upper bound in the polynomial range. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ((Icc 2 (X^2)).filter (fun q : ℕ =>
      q.Prime ∧ (2 : ZMod (q*q))^(q-1) = 1)).card ≤
    ((Ioc X (2*X)).filter Nat.Prime).card

/-- An upper bound along arbitrarily large scales in the remaining
range, restricted to Wieferich primes of order at most 64X. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    ((Ioc (X^2) (2^(32*X)+1)).filter (fun q : ℕ =>
      q.Prime ∧ (2 : ZMod (q*q))^(q-1) = 1 ∧ orderOf (2 : ZMod (q*q)) ≤ 64*X)).card <
    4*((Ioc X (2*X)).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_510034.main := by
  rintro ⟨N,h⟩ h'
  refine ⟨2,2,Set.infinite_of_forall_exists_gt ?_⟩
  intro b
  obtain ⟨X,hX,hb⟩ := h' (N+b+65537)
  have he : ∃ k < 5, ∃ p : ℕ, X < p ∧ p ≤ 2*X ∧ p.Prime ∧ Squarefree (2^(2^k*p)+1 : ℕ) := by
    by_contra! hbad
    have hl := quantitative X (by omega) hbad
    have hu := h X (by omega)
    omega
  obtain ⟨k,_,p,hp,_,_,hs⟩ := he
  refine ⟨2^(2^k*p)+1,⟨hs,two_summands _⟩,?_⟩
  have hc : p ≤ 2^k*p := Nat.le_mul_of_pos_left _ (by positivity)
  have hd : 2^k*p < 2^(2^k*p) := Nat.lt_two_pow_self
  omega

end OMA.R_mo_510034_R1
