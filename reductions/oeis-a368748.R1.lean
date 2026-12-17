import OMAStatements.S_oeis_a368748
import Mathlib

/-!
For odd k use two linear forms at distance k+1. For even k use
t, t²-c and t²+(k+2-c) with t prime, reserving t² inside the gap.
For every other interior position we impose two distinct prime divisors.
This sieve is unconditional. The simultaneous prime values remain open.
-/

namespace OMA.R_oeis_a368748_R1
open OMA.S_oeis_a368748 Finset

/-- At every offset other than the reserved power, we can impose a
prime divisor larger than the gap and avoiding any previous modulus. -/
theorem fresh_factor (e c i g M : ℕ) (hM : 0 < M) (hi : i ≠ c) :
    ∃ q u : ℕ, q.Prime ∧ g < q ∧ ¬ q ∣ M ∧ u^(e+1)+i ≡ c [MOD q] := by
  let D := 3 * (M * g.factorial)
  have hD : 3 ≤ D := Nat.le_mul_of_pos_right _ (Nat.mul_pos hM (Nat.factorial_pos _))
  have avoid (q : ℕ) (hp : q.Prime) (hn : ¬q ∣ D) : g < q ∧ ¬q ∣ M := by
    constructor
    · by_contra! h
      exact hn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (Nat.dvd_factorial hp.pos h) M) 3)
    · exact fun h => hn (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
  have work (b : ℕ) (hb : 0 < b) :
      ∃ u v : ℕ, 3 ≤ v ∧ D ∣ v ∧ u^(e+1) = v*b := by
    refine ⟨b*D,(b*D)^e * D,?_,dvd_mul_left _ _,by ring⟩
    exact hD.trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.mul_pos hb (by omega)) _))
  rcases lt_or_gt_of_ne hi with h|h
  · obtain ⟨u,v,hv,hDv,hu⟩ := work (c-i) (by omega)
    obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd (show v-1 ≠ 1 by omega)
    have he : v ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ v)).mpr hd).symm
    have hh := avoid q hp (fun hq => hp.not_dvd_one
      ((he.dvd_iff (dvd_refl q)).mp (dvd_trans hq hDv)))
    refine ⟨q,u,hp,hh.1,hh.2,?_⟩
    rw [hu]
    exact ((he.mul_right (c-i)).add_right i).trans (by rw [one_mul,Nat.sub_add_cancel h.le])
  · obtain ⟨u,v,hv,hDv,hu⟩ := work (i-c) (by omega)
    obtain ⟨q,hp,hd⟩ := Nat.exists_prime_and_dvd (show v+1 ≠ 1 by omega)
    have hh := avoid q hp (fun hq => hp.not_dvd_one
      ((Nat.dvd_add_iff_right (dvd_trans hq hDv)).mpr hd))
    refine ⟨q,u,hp,hh.1,hh.2,?_⟩
    rw [hu,show v*(i-c)+i = (v+1)*(i-c)+c by
      rw [add_mul,one_mul,add_assoc,Nat.sub_add_cancel h.le]]
    simpa only [zero_mul,zero_add] using (hd.modEq_zero_nat.mul_right (i-c)).add_right c

/-- Adjoin a fresh prime to an existing progression. Neither endpoint
nor the parameter becomes divisible by any prime in the new modulus. -/
theorem extend (e c i g M r : ℕ) (hM : 0 < M) (hc : c < g)
    (hi : 0 < i) (hig : i < g) (hic : i ≠ c)
    (hr : ∀ l : ℕ, l.Prime → l ∣ M →
      ¬ l ∣ r ∧ ¬ r^(e+1) ≡ c [MOD l] ∧ ¬ r^(e+1)+g ≡ c [MOD l]) :
    ∃ q s : ℕ, q.Prime ∧ ¬q ∣ M ∧
      (∀ l : ℕ, l.Prime → l ∣ M*q →
        ¬ l ∣ s ∧ ¬ s^(e+1) ≡ c [MOD l] ∧ ¬ s^(e+1)+g ≡ c [MOD l]) ∧
      (∀ t : ℕ, t ≡ s [MOD M*q] →
        t ≡ r [MOD M] ∧ t^(e+1)+i ≡ c [MOD q]) := by
  obtain ⟨q,u,hq,hg,hn,hu⟩ := fresh_factor e c i g M hM hic
  obtain ⟨s,hs,hsu⟩ := Nat.chineseRemainder (hq.coprime_iff_not_dvd.mpr hn).symm r u
  have he : s^(e+1)+i ≡ c [MOD q] := ((hsu.pow _).add_right i).trans hu
  refine ⟨q,s,hq,hn,?_,?_⟩
  · intro l hl hd
    rcases hl.dvd_mul.mp hd with h|h
    · have hsr := hs.of_dvd h
      obtain ⟨ha,hb,hc'⟩ := hr l hl h
      exact ⟨fun h' => ha ((hsr.dvd_iff (dvd_refl l)).mp h'),
        fun h' => hb ((hsr.pow _).symm.trans h'),
        fun h' => hc' (((hsr.pow _).add_right g).symm.trans h')⟩
    · have heq := (Nat.dvd_prime_two_le hq hl.two_le).mp h
      subst l
      refine ⟨?_,?_,?_⟩
      · intro hd'
        have hs0 : s^(e+1) ≡ 0 [MOD q] :=
          (dvd_trans hd' (dvd_pow_self s (Nat.succ_ne_zero e))).modEq_zero_nat
        have h' : i ≡ c [MOD q] := by
          simpa using (hs0.add_right i).symm.trans he
        exact hic (h'.eq_of_lt_of_lt (by omega) (by omega))
      · intro h'
        have h0 : i ≡ 0 [MOD q] := Nat.ModEq.add_left_cancel' (s^(e+1))
          (by rw [add_zero]; exact he.trans h'.symm)
        exact (Nat.not_dvd_of_pos_of_lt hi (by omega : i < q)) (Nat.modEq_zero_iff_dvd.mp h0)
      · intro h'
        have h0 := Nat.ModEq.add_left_cancel' (s^(e+1)) (he.trans h'.symm)
        exact hig.ne (h0.eq_of_lt_of_lt (by omega) hg)
  · intro t ht
    exact ⟨(ht.of_dvd (dvd_mul_right _ _)).trans hs,
      (((ht.of_dvd (dvd_mul_left _ _)).pow _).add_right i).trans he⟩

/-- Sieve the entire interior except for the offset c. In the linear
case c = 0, so no position is excepted. -/
theorem sieve (e c g : ℕ) (hc : c < g) :
    ∃ M r : ℕ, 0 < M ∧
      (∀ l : ℕ, l.Prime → l ∣ M →
        ¬ l ∣ r ∧ ¬ r^(e+1) ≡ c [MOD l] ∧ ¬ r^(e+1)+g ≡ c [MOD l]) ∧
      (∀ t : ℕ, t ≡ r [MOD M] → c ≤ t^(e+1) →
        ∀ i : ℕ, 0 < i → i < g → i ≠ c → ¬ IsPrimePow (t^(e+1)-c+i)) := by
  suffices hs : ∀ j : ℕ, j ≤ g → ∃ M r : ℕ, 0 < M ∧
      (∀ l : ℕ, l.Prime → l ∣ M →
        ¬ l ∣ r ∧ ¬ r^(e+1) ≡ c [MOD l] ∧ ¬ r^(e+1)+g ≡ c [MOD l]) ∧
      (∀ t : ℕ, t ≡ r [MOD M] → c ≤ t^(e+1) →
        ∀ i : ℕ, 0 < i → i < j → i ≠ c → ¬ IsPrimePow (t^(e+1)-c+i)) from hs g le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨1,0,by decide,fun l hl hd => (hl.not_dvd_one hd).elim,
      fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ j ih =>
    intro hj
    obtain ⟨M,r,hM,hr,hs⟩ := ih (by omega)
    by_cases h : j = 0 ∨ j = c
    · exact ⟨M,r,hM,hr,fun t ht hc' i hi hij hne =>
        hs t ht hc' i hi (by omega) hne⟩
    obtain ⟨p,s,hp,_,h₁,h₂⟩ := extend e c j g M r hM hc (by omega) hj (by omega) hr
    obtain ⟨q,u,hq,hn,h₃,h₄⟩ :=
      extend e c j g (M*p) s (Nat.mul_pos hM hp.pos) hc (by omega) hj (by omega) h₁
    refine ⟨M*p*q,u,Nat.mul_pos (Nat.mul_pos hM hp.pos) hq.pos,h₃,?_⟩
    intro t ht hc' i hi hij hne
    obtain ⟨hts,htq⟩ := h₄ t ht
    obtain ⟨htr,htp⟩ := h₂ t hts
    by_cases hij' : i = j
    · subst i
      intro hpp
      have hh := isPrimePow_iff_unique_prime_dvd.mp hpp
      have aux (l : ℕ) (hl : t^(e+1)+j ≡ c [MOD l]) : l ∣ t^(e+1)-c+j := by
        rw [show t^(e+1)-c+j = t^(e+1)+j-c by omega]
        exact hl.symm.dvd'
      have hqp : q = p := hh.unique ⟨hq,aux q htq⟩ ⟨hp,aux p htp⟩
      exact hn (hqp.symm ▸ dvd_mul_left p M)
    exact hs t htr hc' i hi (by omega) hne

private theorem gap_value {x y k : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x < y)
    (hgap : ∀ m ∈ Ioo x y, ¬ Nat.Prime m)
    (hcard : ((Ioo x y).filter (fun m => ¬ IsPrimePow m)).card = k) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  let n := Nat.count Nat.Prime x
  have hn : Nat.nth Nat.Prime n = x := Nat.nth_count hx
  have hlt : x < Nat.nth Nat.Prime (n+1) := by
    rw [← hn]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have hnext : Nat.nth Nat.Prime (n+1) = y := by
    apply le_antisymm
    · by_contra! hgt
      have hle := Nat.le_nth_of_lt_nth_succ hgt hy
      omega
    · by_contra! hlt'
      exact hgap _ (mem_Ioo.mpr ⟨hlt,hlt'⟩) (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n+1))
  refine ⟨n+1,by omega,?_⟩
  simpa only [a,prime,Nat.add_sub_cancel,hn,hnext] using hcard

private theorem not_prime {n : ℕ} (h : ¬ IsPrimePow n) : ¬ n.Prime :=
  fun hp => h (by rw [isPrimePow_nat_iff]; exact ⟨n,1,hp,by decide,by simp⟩)

theorem linear_gap {x g : ℕ} (hx : x.Prime) (hy : (x+g).Prime) (hg : 0 < g)
    (h : ∀ i : ℕ, 0 < i → i < g → ¬ IsPrimePow (x+i)) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = g-1 := by
  have hn (m : ℕ) (hm : m ∈ Ioo x (x+g)) : ¬ IsPrimePow m := by
    rw [mem_Ioo] at hm
    simpa only [Nat.add_sub_of_le hm.1.le] using h (m-x) (by omega) (by omega)
  apply gap_value hx hy (by omega) (fun m hm => not_prime (hn m hm))
  rw [filter_true_of_mem hn,Nat.card_Ioo]
  omega

theorem single_exception {x g c w : ℕ} (hx : x.Prime) (hy : (x+g).Prime)
    (hw : IsPrimePow w) (hw' : ¬ Nat.Prime w) (hs : x+c = w) (h₁ : 0 < c) (h₂ : c < g)
    (h : ∀ i : ℕ, 0 < i → i < g → i ≠ c → ¬ IsPrimePow (x+i)) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = g-2 := by
  have hn (m : ℕ) (hm : m ∈ Ioo x (x+g)) (hne : m ≠ w) : ¬ IsPrimePow m := by
    rw [mem_Ioo] at hm
    simpa only [Nat.add_sub_of_le hm.1.le] using h (m-x) (by omega) (by omega) (by omega)
  have hm : w ∈ Ioo x (x+g) := mem_Ioo.mpr (by omega)
  apply gap_value hx hy (by omega)
  · intro m hu
    by_cases he : m = w
    · exact he.symm ▸ hw'
    exact not_prime (hn m hu he)
  · have hf : ((Ioo x (x+g)).filter (fun m => ¬ IsPrimePow m)) =
        (Ioo x (x+g)).erase (w) := by
      ext m
      rw [mem_filter,mem_erase]
      exact ⟨fun ⟨hu,hv⟩ => ⟨fun he => hv
        (he.symm ▸ hw),hu⟩,
        fun ⟨he,hu⟩ => ⟨hu,hn m hu he⟩⟩
    rw [hf,card_erase_of_mem hm,Nat.card_Ioo]
    omega

private theorem two_factors {n : ℕ} (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (ha : p ∣ n) (hb : q ∣ n) : ¬ IsPrimePow n :=
  fun h => hne ((isPrimePow_iff_unique_prime_dvd.mp h).unique ⟨hp,ha⟩ ⟨hq,hb⟩)

private theorem small (k : ℕ) (h : k = 0 ∨ k = 2 ∨ k = 8) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  rcases h with rfl|rfl|rfl
  · exact gap_value (x:=2) (y:=3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · apply single_exception (x:=13) (g:=4) (c:=3) (w:=16) (by decide) (by decide)
      (by rw [isPrimePow_nat_iff]; exact ⟨2,4,by decide,by decide,by decide⟩)
      (by decide) rfl (by decide) (by decide)
    intro i hi hg he
    interval_cases i
    · exact two_factors 2 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact two_factors 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact (he rfl).elim
  · apply single_exception (x:=241) (g:=10) (c:=2) (w:=243) (by norm_num) (by norm_num)
      (by rw [isPrimePow_nat_iff]; exact ⟨3,5,by decide,by decide,by decide⟩)
      (by norm_num) rfl (by decide) (by decide)
    intro i hi hg he
    interval_cases i
    · exact two_factors 2 11 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    · exact (he rfl).elim
    · exact two_factors 2 61 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    · exact two_factors 5 7 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    · exact two_factors 2 3 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    · exact two_factors 13 19 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    · exact two_factors 2 31 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    · exact two_factors 3 83 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
    · exact two_factors 2 5 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)

/-- Dickson for two linear forms on a reduced progression. -/
def H1 : Prop :=
  ∀ g M r : ℕ, 0 < g → g%2 = 0 → 0 < M →
    (∀ l : ℕ, l.Prime → l ∣ M → ¬ l ∣ r ∧ ¬ l ∣ r+g) →
    ∃ t : ℕ, t ≡ r [MOD M] ∧ t.Prime ∧ (t+g).Prime

/-- A special case of Schinzel's hypothesis H on a progression.
The forms are t, t²-c, t²+(g-c). The choice c = 2 or 12 makes c
a nonsquare and avoids an obstruction at 5. At 3 take t = 1, using
(g-c) % 3 ≠ 2. At 2 take t odd. At larger primes not dividing M
there are at most five forbidden residues. -/
def H2 : Prop :=
  ∀ c g M r : ℕ, (c = 2 ∨ c = 12) → c < g → g%2 = 0 → (g-c)%3 ≠ 2 → 0 < M →
    (∀ l : ℕ, l.Prime → l ∣ M →
      ¬ l ∣ r ∧ ¬ r^2 ≡ c [MOD l] ∧ ¬ r^2+g ≡ c [MOD l]) →
    ∃ t : ℕ, t ≡ r [MOD M] ∧ c ≤ t^2 ∧ t.Prime ∧ (t^2-c).Prime ∧ (t^2-c+g).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368748.main := by
  intro h₁ h₂ k
  by_cases hk : k = 0 ∨ k = 2 ∨ k = 8
  · exact small k hk
  by_cases he : k%2 = 0
  · let c : ℕ := if k%3 = 2 then 12 else 2
    have hc : c = 2 ∨ c = 12 := by unfold c; split <;> simp
    have hg : c < k+2 := by unfold c; split <;> omega
    have hm : (k+2-c)%3 ≠ 2 := by unfold c; split <;> omega
    obtain ⟨M,r,hM,hr,hs⟩ := sieve 1 c (k+2) hg
    obtain ⟨t,ht,htc,hp,hx,hy⟩ := h₂ c (k+2) M r hc hg (by omega) hm hM hr
    have hpp : IsPrimePow (t^2) := by
      rw [isPrimePow_nat_iff]
      exact ⟨t,2,hp,by decide,rfl⟩
    have hnp : ¬ Nat.Prime (t^2) := by
      intro h
      have hh := (Nat.dvd_prime_two_le h hp.two_le).mp (dvd_pow_self t (by decide : 2 ≠ 0))
      have hlt := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
      rw [mul_one,← pow_two] at hlt
      omega
    exact single_exception hx hy hpp hnp (Nat.sub_add_cancel htc) (by omega) hg (hs t ht htc)
  · obtain ⟨M,r,hM,hr,hs⟩ := sieve 0 0 (k+1) (by omega)
    have hu : ∀ l : ℕ, l.Prime → l ∣ M → ¬l ∣ r ∧ ¬l ∣ r+(k+1) := by
      intro l hp hd
      obtain ⟨ha,_,hb⟩ := hr l hp hd
      exact ⟨ha,fun h => hb (by simpa only [zero_add,pow_one] using h.modEq_zero_nat)⟩
    obtain ⟨t,ht,hx,hy⟩ := h₁ (k+1) M r (by omega) (by omega) hM hu
    apply linear_gap hx hy (by omega)
    intro i hi hu'
    simpa only [zero_add,pow_one,Nat.sub_zero] using hs t ht (Nat.zero_le _) i hi hu' hi.ne'

end OMA.R_oeis_a368748_R1
