import OMAStatements.S_mo_336569
import Mathlib

/-!
# A pairing obstruction and a crossing criterion for the gcd sum
Source: Nilotpal Kanti Sinha, https://mathoverflow.net/questions/336569
Credit: @huynd2210

For any odd prime p the sum is negative at 2p, and for p > 3 it is
positive at 4p. Pair each odd r with its double when available. The
multiples of four contribute zero. This leaves p or 2p summands, with
one or two exceptional terms whose absolute value is p.

For a positive result we isolate the downward crossings of the Mertens
walk from 0 to −1. The source observes the prime specialization. We
separate a lower bound on visits from a distribution estimate on blocks
where there are many such visits. Both estimates remain conjectural.
-/

namespace OMA.R_mo_336569_R1

open ArithmeticFunction Finset

private theorem split_range (f : ℕ → ℤ) (m : ℕ) :
    (∑ r ∈ range (2*m), f r) =
    (∑ i ∈ range m, f (2*i)) + ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    ring

private theorem even_term (m r : ℕ) :
    moebius (2*r) * (Nat.gcd (2*m) (2*r) : ℤ) =
      if r % 2 = 1 then (-2) * (moebius r * (Nat.gcd (2*m) r : ℤ)) else 0 := by
  split
  next h =>
    have hcop : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime Nat.prime_two,
      Nat.gcd_mul_left, hcop.gcd_mul_left_cancel]
    push_cast
    ring
  next h =>
    have h4 : 4 ∣ 2*r := by omega
    rw [moebius_eq_zero_of_not_squarefree (fun hs =>
      absurd (hs 2 h4) (by decide)), zero_mul]

/-- Pair the odd terms with their doubles below the cutoff. -/
theorem paired {m : ℕ} (hm : 0 < m) :
    (∑ r ∈ Ico 1 (2*m), moebius r * (Nat.gcd (2*m) r : ℤ)) =
    ∑ i ∈ range m, (if 2*i+1 < m then (-1 : ℤ) else 1) *
      (moebius (2*i+1) * (Nat.gcd (2*m) (2*i+1) : ℤ)) := by
  let f := fun r => moebius r * (Nat.gcd (2*m) r : ℤ)
  change (∑ r ∈ Ico 1 (2*m), f r) = _
  rw [sum_Ico_eq_sub f (by omega), sum_range_one, show f 0 = 0 by simp [f], sub_zero,
    split_range]
  have hev : (∑ i ∈ range m, f (2*i)) =
      ∑ i ∈ range m, if 2*i+1 < m then (-2) * f (2*i+1) else 0 := by
    simp only [f, even_term]
    rw [← sum_filter, ← sum_filter]
    refine sum_bij' (fun r _ => r/2) (fun i _ => 2*i+1) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mem_filter, mem_range]
    · intros; omega
    · intros; omega
    · intros; omega
    · intros; omega
    · intro a ha
      rw [show 2*(a/2)+1 = a by omega]
  rw [hev, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change (if 2*i+1 < m then (-2) * f (2*i+1) else 0) + f (2*i+1) =
    _ * f (2*i+1)
  split <;> ring

private theorem unit_bound {p r m : ℕ} (hp : p.Prime) (hr : r%2 = 1)
    (hd : ¬ p ∣ r) (hm : m = p ∨ m = 2*p) :
    |(if r < m then (-1 : ℤ) else 1) *
      (moebius r * (Nat.gcd (2*m) r : ℤ))| ≤ 1 := by
  have hc := hp.coprime_iff_not_dvd.mpr hd
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ r by omega)
  have he : Nat.Coprime (2*m) r := by
    rcases hm with rfl | rfl
    · exact h2.mul_left hc
    · exact h2.mul_left (h2.mul_left hc)
  rw [he.gcd_eq_one]
  split <;> simpa using (abs_moebius_le_one (n := r))

theorem twice_prime {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (∑ r ∈ Ico 1 (2*p), moebius r * (Nat.gcd (2*p) r : ℤ)) ≤ -1 := by
  have ho : p%2 = 1 := by obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega); omega
  rw [paired hp.pos]
  calc
    _ ≤ ∑ i ∈ range p, ((1 : ℤ) - if i = p/2 then (p : ℤ)+1 else 0) := by
      apply sum_le_sum
      intro i hi
      simp only [mem_range] at hi
      by_cases h : i = p/2
      · rw [if_pos h, show 2*i+1 = p by omega, if_neg (by omega : ¬ p < p),
          moebius_apply_prime hp, Nat.gcd_mul_left_left]
        omega
      · rw [if_neg h, sub_zero]
        have hd : ¬ p ∣ 2*i+1 := by
          rintro ⟨k,hk⟩
          have hk2 : k < 2 := (Nat.mul_lt_mul_left hp.pos).mp (by omega)
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> omega
        exact (abs_le.mp (unit_bound hp (by omega) hd (Or.inl rfl))).2
    _ = -1 := by
      rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_range.mpr (by omega : p/2 < p))]
      simp

theorem four_times_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    2 ≤ ∑ r ∈ Ico 1 (4*p), moebius r * (Nat.gcd (4*p) r : ℤ) := by
  have ho : p%2 = 1 := by obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega); omega
  have h3 : Nat.Coprime 3 p := Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => by
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega)
  rw [show 4*p = 2*(2*p) by omega, paired (by omega)]
  calc
    (2 : ℤ) = ∑ i ∈ range (2*p), ((-1 : ℤ) + (if i = p/2 then (p : ℤ)+1 else 0) +
            (if i = 3*p/2 then (p : ℤ)+1 else 0)) := by
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
        if_pos (mem_range.mpr (by omega : p/2 < 2*p)),
        if_pos (mem_range.mpr (by omega : 3*p/2 < 2*p))]
      simp
      omega
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      simp only [mem_range] at hi
      by_cases h : i = p/2
      · rw [if_pos h, if_neg (by omega : i ≠ 3*p/2), show 2*i+1 = p by omega,
          if_pos (by omega : p < 2*p), moebius_apply_prime hp,
          Nat.gcd_eq_right (⟨4, by omega⟩ : p ∣ 2*(2*p))]
        ring_nf
        omega
      rw [if_neg h]
      by_cases h' : i = 3*p/2
      · have hg : Nat.gcd (2*(2*p)) (3*p) = p := by
          rw [show 2*(2*p) = p*4 by omega, mul_comm 3, Nat.gcd_mul_left]
          simp
        rw [if_pos h', show 2*i+1 = 3*p by omega, if_neg (by omega : ¬ 3*p < 2*p),
          isMultiplicative_moebius.map_mul_of_coprime h3, moebius_apply_prime Nat.prime_three,
          moebius_apply_prime hp, hg]
        ring_nf
        omega
      rw [if_neg h', add_zero, add_zero]
      have hd : ¬ p ∣ 2*i+1 := by
        rintro ⟨k,hk⟩
        have hk4 : k < 4 := (Nat.mul_lt_mul_left hp.pos).mp (by omega)
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> omega
      exact (abs_le.mp (unit_bound hp (by omega) hd (Or.inr rfl))).1

/-- The downward steps of the Mertens walk from zero are exactly
the indices n with M(n−1)=0 and μ(n)=−1. -/
theorem crossing {n : ℕ} (hn : 0 < n) :
    ((∑ r ∈ Ico 1 n, moebius r) = 0 ∧ (∑ r ∈ Ico 1 (n+1), moebius r) < 0) ↔
    ((∑ r ∈ Ico 1 n, moebius r) = 0 ∧ moebius n = -1) := by
  rw [sum_Ico_eq_sub _ (show 1 ≤ n+1 by omega), sum_range_succ, sum_Ico_eq_sub _ (show 1 ≤ n by omega)]
  have := abs_le.mp (abs_moebius_le_one (n := n))
  omega

theorem at_prime {p : ℕ} (hp : p.Prime) :
    (∑ r ∈ Ico 1 p, moebius r * (Nat.gcd p r : ℤ)) =
    ∑ r ∈ Ico 1 p, moebius r := by
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hr
  have hc : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.le_of_dvd hl h).not_gt hu
  simp [hc.gcd_eq_one]

/-- More than the fourth root of the block scale in downward crossings,
on arbitrarily large blocks. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B < k ∧
    k < ((Ico (k^4) (2*k^4)).filter (fun n =>
      (∑ r ∈ Ico 1 n, moebius r) = 0 ∧ (∑ r ∈ Ico 1 (n+1), moebius r) < 0)).card

/-- A lower bound on prime incidence among the crossings, allowing
a fourth-root additive error in the count of all crossings. -/
def H2 : Prop :=
  ∃ K C : ℕ, ∀ k : ℕ, K < k →
    let S := (Ico (k^4) (2*k^4)).filter (fun n =>
      (∑ r ∈ Ico 1 n, moebius r) = 0 ∧ moebius n = -1)
    S.card ≤ k + C * (1 + Nat.log 2 k) * (S.filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_336569.main := by
  rintro h₁ ⟨K,C,h₂⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨k,hk,hc⟩ := h₁ (max b K)
  have hk4 : k ≤ k^4 := Nat.le_self_pow (by decide) k
  let S := (Ico (k^4) (2*k^4)).filter (fun n =>
    (∑ r ∈ Ico 1 n, moebius r) = 0 ∧ moebius n = -1)
  have hS : k < S.card := by
    refine lt_of_lt_of_le hc (card_le_card ?_)
    intro n hn
    obtain ⟨hm,he⟩ := mem_filter.mp hn
    have := (mem_Ico.mp hm).1
    exact mem_filter.mpr ⟨hm, (crossing (by omega : 0 < n)).mp he⟩
  have hbound : S.card ≤ k + C * (1 + Nat.log 2 k) * (S.filter Nat.Prime).card :=
    h₂ k (by omega)
  have hpos : 0 < (S.filter Nat.Prime).card := by
    by_contra! h
    rw [show (S.filter Nat.Prime).card = 0 by omega, mul_zero, add_zero] at hbound
    omega
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨hs,hp⟩ := mem_filter.mp hp
  obtain ⟨hm,he,_⟩ := mem_filter.mp hs
  have := (mem_Ico.mp hm).1
  exact ⟨p, ⟨hp.pos, (at_prime hp).trans he⟩, by omega⟩

end OMA.R_mo_336569_R1
