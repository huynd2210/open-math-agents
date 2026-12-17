import OMAStatements.S_oeis_a070965
import Mathlib

/-!
# Prime transfers for the Möbius recursion
Source: https://oeis.org/A070965
Credit: @huynd2210

Every attained value occurs at arbitrarily large indices. Also, for an
odd prime p with 2p−1 prime, a(2p+1) = 1−2a(p). The reason is that
2p−2 and p−1 have the same squarefree divisors. No distribution result
on primes is used in these identities.

For odd values already seen at indices 2p+1 with p an odd prime, we ask
for two transfers to prime indices q. The first would implement z ↦ 1−2z,
the second z ↦ −z. These two maps generate all odd integers from 1 by
signed binary descent. Prime successors then supply all even integers.
The transfer hypotheses are sufficient conditions, not claimed necessary.
-/

namespace OMA.R_oeis_a070965_R1

open ArithmeticFunction Finset OMA.S_oeis_a070965

/-- Transfer to a prime q for which 2q−1 is also prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → a (2*p+1) % 2 = 1 →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ a q = a (2*p+1) ∧ (2*q-1).Prime

/-- Transfer to a prime q with zero at the doubled index. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2 < p → a (2*p+1) % 2 = 1 →
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ a q = a (2*p+1) ∧ a (2*q) = 0

theorem step {n : ℕ} (hn : 0 < n) :
    a (n+1) = ∑ d ∈ n.divisors, a d * moebius d := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [a]
  exact sum_attach _ (fun d => a d * moebius d)

theorem one : a 1 = 1 := by rw [a]

theorem two : a 2 = 1 := by
  simpa [one, moebius_apply_one] using step (n := 1) (by decide)

theorem after_prime {p : ℕ} (hp : p.Prime) : a (p+1) = 1 - a p := by
  rw [step hp.pos, hp.sum_divisors, one, moebius_apply_one, moebius_apply_prime hp]
  ring

theorem after_twice {p : ℕ} (hp : p.Prime) (hl : 2 < p) :
    a (2*p+1) = a (2*p) - a p := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hl.ne
  have h₁ : 1 ∉ ({2,p,2*p} : Finset ℕ) := by simp; omega
  have h₂ : 2 ∉ ({p,2*p} : Finset ℕ) := by simp; omega
  have h₃ : p ∉ ({2*p} : Finset ℕ) := by simp; omega
  have hD : (2*p).divisors = {1,2,p,2*p} := by
    symm
    apply eq_of_subset_of_card_le
    · intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rcases hd with rfl|rfl|rfl|rfl
      · exact one_dvd _
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
      · exact dvd_refl _
    · rw [hc.card_divisors_mul, Nat.prime_two.divisors, hp.divisors,
        card_pair (by decide : (1:ℕ) ≠ 2), card_pair hp.ne_one.symm,
        card_insert_of_notMem h₁, card_insert_of_notMem h₂,
        card_insert_of_notMem h₃, card_singleton]
  rw [step (by omega), hD, sum_insert h₁, sum_insert h₂, sum_insert h₃,
    sum_singleton, isMultiplicative_moebius.map_mul_of_coprime hc,
    moebius_apply_prime hp, moebius_apply_prime Nat.prime_two, moebius_apply_one,
    one, two]
  ring

/-- Increasing exponents without changing the support does not affect the sum. -/
theorem same_support {x y k : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hxy : x ∣ y) (hyx : y ∣ x ^ k) (hk : k ≠ 0) : a (x+1) = a (y+1) := by
  rw [step hx, step hy]
  refine sum_subset (Nat.divisors_subset_of_dvd hy.ne' hxy) ?_
  intro d hd hn
  have h : ¬ Squarefree d := by
    intro hs
    have hdp := (Nat.mem_divisors.mp hd).1.trans hyx
    exact hn (Nat.mem_divisors.mpr ⟨(hs.dvd_pow_iff_dvd hk).mp hdp, hx.ne'⟩)
  rw [moebius_eq_zero_of_not_squarefree h, mul_zero]

theorem affine {p : ℕ} (hp : p.Prime) (hl : 2 < p) (hr : (2*p-1).Prime) :
    a (2*p+1) = 1 - 2*a p := by
  have hd : 2 ∣ p-1 := by
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two hl.ne'
    exact ⟨v, by omega⟩
  have he := same_support (x := p-1) (y := 2*(p-1)) (k := 2)
    (by omega) (by omega) (dvd_mul_left _ _) (by
      rw [sq]; exact Nat.mul_dvd_mul hd (dvd_refl _)) (by decide)
  rw [show p-1+1=p by omega, show 2*(p-1)+1=2*p-1 by omega] at he
  have hr' := after_prime hr
  rw [show 2*p-1+1=2*p by omega, ← he] at hr'
  rw [after_twice hp hl, hr']
  ring

theorem seven : a 7 = 1 := by
  have h3 : a 3 = 0 := by
    have e := after_prime Nat.prime_two
    rw [two] at e
    exact e.trans (by decide)
  have he := affine (p := 3) (by decide) (by decide) (by decide)
  rw [h3] at he
  exact he.trans (by decide)

/-- Every value that occurs even once has unboundedly many witnesses. -/
theorem repeats {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    ∃ j : ℕ, B < j ∧ a j = a n := by
  have h : ∃ x : ℕ, 1 < x ∧ a (x+1) = a n := by
    by_cases h : 2 < n
    · exact ⟨n-1, by omega, by rw [Nat.sub_add_cancel hn]⟩
    refine ⟨6, by decide, ?_⟩
    rcases (by omega : n = 1 ∨ n = 2) with rfl|rfl
    · exact seven.trans one.symm
    · exact seven.trans two.symm
  obtain ⟨x,hx,e⟩ := h
  have hpow : B+1 < x^(B+1) := Nat.lt_pow_self hx
  refine ⟨x^(B+1)+1, by omega, ?_⟩
  exact (same_support (by omega : 0 < x) (by omega : 0 < x^(B+1))
    (dvd_pow_self _ (Nat.succ_ne_zero B)) (dvd_refl _) (Nat.succ_ne_zero B)).symm.trans e

/-- Abstract signed descent, independent of the recurrence. -/
theorem signed_descent (P : ℤ → Prop) (h1 : P 1)
    (neg : ∀ z, z % 2 = 1 → P z → P (-z))
    (grow : ∀ z, z % 2 = 1 → P z → P (1-2*z)) :
    ∀ z, z % 2 = 1 → P z := by
  intro z hz
  induction z using WellFounded.induction (measure (fun t : ℤ => t.natAbs)).wf with
  | h z ih =>
    by_cases hp : z = 1
    · exact hp.symm ▸ h1
    by_cases hm : z = -1
    · rw [hm]; exact neg 1 (by decide) h1
    by_cases ho : ((1-z)/2) % 2 = 1
    · have hsmall : ((1-z)/2).natAbs < z.natAbs := by omega
      have hh := grow _ ho (ih _ hsmall ho)
      rwa [show 1-2*((1-z)/2) = z by omega] at hh
    · have ho' : ((1+z)/2) % 2 = 1 := by omega
      have hsmall : ((1+z)/2).natAbs < z.natAbs := by omega
      have hh := grow _ ho' (ih _ hsmall ho')
      rw [show 1-2*((1+z)/2) = -z by omega] at hh
      simpa only [neg_neg] using neg (-z) (by omega) hh

theorem odd_coverage (h₁ : H1) (h₂ : H2) :
    ∀ z : ℤ, z % 2 = 1 → ∃ p : ℕ, p.Prime ∧ 2 < p ∧ a (2*p+1) = z := by
  apply signed_descent
  · exact ⟨3, by decide, by decide, seven⟩
  · rintro z hz ⟨p,hp,hl,rfl⟩
    obtain ⟨q,hq,hlq,he,h0⟩ := h₂ p hp hl hz
    exact ⟨q,hq,hlq,by rw [after_twice hq hlq, h0, he, zero_sub]⟩
  · rintro z hz ⟨p,hp,hl,rfl⟩
    obtain ⟨q,hq,hlq,he,hr⟩ := h₁ p hp hl hz
    exact ⟨q,hq,hlq,by rw [affine hq hlq hr, he]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a070965.main := by
  intro h₁ h₂ z
  by_cases hz : z % 2 = 1
  · obtain ⟨p,_,_,he⟩ := odd_coverage h₁ h₂ z hz
    exact ⟨_, by omega, he⟩
  · obtain ⟨p,hp,hl,he⟩ := odd_coverage h₁ h₂ (1-z) (by omega)
    obtain ⟨q,hq,_,hqv,_⟩ := h₁ p hp hl (by omega)
    exact ⟨q+1, by omega, by rw [after_prime hq, hqv, he]; omega⟩

end OMA.R_oeis_a070965_R1
