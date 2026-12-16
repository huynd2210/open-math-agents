import OMAStatements.S_oeis_a110078

/-!
# Exact cancellation of the factor 3 in the divisor-sum counts

Credit: @huynd2210
Source: https://oeis.org/A110078

As suggested by desk plan #2396336, remove the 3-part. A solution has
3-adic order 0, 1 or 3. Multiplication by 9 pairs the entire middle
class at n with the entire last class at n+1, since σ(27) = 10 σ(3).
Thus strict increase reduces to two comparisons on 3-free integers.
-/

namespace OMA.R_oeis_a110078_R1
open OMA.S_oeis_a110078

lemma three_sum (e : ℕ) : 2 * sigma (3^e) + 1 = 3^(e+1) := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ _ (e+1)]
    omega

lemma odd_residues (k : ℕ) :
    3^(2*k+1) % 20 = 3 ∨ 3^(2*k+1) % 20 = 7 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

lemma smooth_three (n m : ℕ) (hm : 0 < m) (hd : 3^m-1 ∣ 2*10^n) :
    m = 1 ∨ m = 2 ∨ m = 4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m % 2 = 0
    · obtain ⟨k,hk⟩ : ∃ k, m = k+k := ⟨m/2, by omega⟩
      subst m
      have sub : 3^k-1 ∣ 3^(k+k)-1 := by
        refine ⟨3^k+1,?_⟩
        rw [pow_add]
        have hp : 0 < 3^k := by positivity
        have hh : 3^k = (3^k-1)+1 := by omega
        nlinarith [Nat.sub_add_cancel (show 1 ≤ 3^k*3^k from Nat.mul_pos hp hp)]
      rcases ih k (by omega) (by omega) (sub.trans hd) with h|h|h
      · omega
      · omega
      · subst k
        have hd' : 41 ∣ 2*10^n := dvd_trans (by decide : 41 ∣ 3^(4+4)-1) hd
        have hc := (show Nat.Coprime 41 2 by decide).mul_right
          ((show Nat.Coprime 41 10 by decide).pow_right n)
        have eq := hc.gcd_eq_one
        rw [Nat.gcd_eq_left hd'] at eq
        omega
    · obtain ⟨k,hk⟩ : ∃ k, m = 2*k+1 := ⟨m/2,by omega⟩
      have hr := odd_residues k
      rw [← hk] at hr
      let d := (3^m-1)/2
      have he : 3^m-1 = 2*d := by unfold d; omega
      rw [he] at hd
      have hd' : d ∣ 10^n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
      have hc : Nat.Coprime d 10 := by
        have hh : d % 10 = 1 ∨ d % 10 = 3 := by
          have hz : (0:ℤ) ≤ (↑(3^m:ℕ):ℤ) / 20 := by positivity
          unfold d
          omega
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
        rcases hh with h|h <;> rw [h] <;> decide
      have eq := (hc.pow_right n).gcd_eq_one
      rw [Nat.gcd_eq_left hd'] at eq
      by_cases h1 : m = 1
      · exact Or.inl h1
      have hl : 3^2 ≤ (3:ℕ)^m := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at hl
      omega

lemma s3 : sigma 3 = 4 := by
  have h := three_sum 1
  norm_num at h
  omega

lemma s27 : sigma 27 = 40 := by
  have h := three_sum 3
  norm_num at h
  omega

lemma smul {k m : ℕ} (h : Nat.Coprime k m) :
    sigma (k*m) = sigma k * sigma m := h.sum_divisors_mul

lemma three_free {m : ℕ} (hm : ¬ 3 ∣ m) : Nat.Coprime 3 m :=
  (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr hm

lemma split_row (n : ℕ) :
    let S (d : ℕ) := {m : ℕ | 1 ≤ m ∧ ¬ 3 ∣ m ∧ d * sigma m = 10^n}
    {x : ℕ | 1 ≤ x ∧ sigma x = 10^n} =
      S 1 ∪ ((fun m => 3*m) '' S 4 ∪ (fun m => 27*m) '' S 40) := by
  intro S
  ext x
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show x ≠ 0 by omega) 3 (by decide)
    have mp : 1 ≤ m := by
      by_contra! hlt
      have : m = 0 := by omega
      simp [this] at hx
    rw [smul ((three_free hm).pow_left e)] at h
    have d : 3^(e+1)-1 ∣ 2*10^n := by
      refine ⟨sigma m,?_⟩
      rw [← h, ← three_sum, Nat.add_sub_cancel, mul_assoc]
    rcases smooth_three n (e+1) (by omega) d with he|he|he
    · have : e = 0 := by omega
      subst e
      simp only [pow_zero,one_mul] at *
      exact Or.inl ⟨mp,hm,by simpa [sigma] using h⟩
    · have : e = 1 := by omega
      subst e
      rw [pow_one,s3] at h
      exact Or.inr (Or.inl ⟨m,⟨mp,hm,h⟩,by simp⟩)
    · have : e = 3 := by omega
      subst e
      rw [show (3:ℕ)^3 = 27 by decide,s27] at h
      exact Or.inr (Or.inr ⟨m,⟨mp,hm,h⟩,rfl⟩)
  · rintro (⟨hp,_,h⟩ | ⟨m,⟨hp,hm,h⟩,rfl⟩ | ⟨m,⟨hp,hm,h⟩,rfl⟩)
    · exact ⟨hp,by simpa using h⟩
    · exact ⟨Nat.mul_pos (by decide : 0 < 3) hp,by rw [smul (three_free hm),s3,h]⟩
    · have hc : Nat.Coprime 27 m := (three_free hm).pow_left 3
      exact ⟨Nat.mul_pos (by decide : 0 < 27) hp,by rw [smul hc,s27,h]⟩

lemma row_count (n : ℕ) :
    let S (d : ℕ) := {m : ℕ | 1 ≤ m ∧ ¬ 3 ∣ m ∧ d * sigma m = 10^n}
    a n = (S 1).ncard + ((S 4).ncard + (S 40).ncard) := by
  intro S
  have fin (d : ℕ) (hd : 1 ≤ d) : (S d).Finite := by
    refine (Set.finite_Iic (10^n)).subset ?_
    rintro m ⟨_,_,he⟩
    change m ≤ 10^n
    rw [← he]
    have hm : m ≤ sigma m := by
      unfold sigma
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    exact hm.trans (Nat.le_mul_of_pos_left _ hd)
  let f (m : ℕ) := 3*m
  let g (m : ℕ) := 27*m
  have d₁ : Disjoint (S 1) (f '' S 4 ∪ g '' S 40) := by
    apply Set.disjoint_left.mpr
    rintro m ⟨_,hm,_⟩ (⟨x,_,rfl⟩ | ⟨x,_,rfl⟩)
    · exact hm (dvd_mul_right _ _)
    · exact hm (dvd_mul_of_dvd_left (by decide : 3 ∣ 27) x)
  have d₂ : Disjoint (f '' S 4) (g '' S 40) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,⟨_,hx,_⟩,rfl⟩ ⟨y,_,he⟩
    change 27*y = 3*x at he
    exact hx ⟨3*y,by omega⟩
  have hf : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h
  have hg : Function.Injective g := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 27) h
  have ff := (fin 4 (by decide)).image f
  have fg := (fin 40 (by decide)).image g
  unfold a
  rw [split_row n]
  change (S 1 ∪ (f '' S 4 ∪ g '' S 40)).ncard = _
  rw [Set.ncard_union_eq d₁ (fin 1 le_rfl) (ff.union fg),Set.ncard_union_eq d₂ ff fg,
    Set.ncard_image_of_injective _ hf,Set.ncard_image_of_injective _ hg]

/-- Comparison after canceling the entire class of 3-adic order one. -/
lemma cancel (n : ℕ) :
    let C (d k : ℕ) := {m : ℕ | 1 ≤ m ∧ ¬ 3 ∣ m ∧ d * sigma m = 10^k}.ncard
    a n < a (n+1) ↔ C 1 n + C 40 n < C 1 (n+1) + C 4 (n+1) := by
  intro C
  have h : C 40 (n+1) = C 4 n := by
    unfold C
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq,pow_succ]
    omega
  have e (k : ℕ) : a k = C 1 k + (C 4 k + C 40 k) := row_count k
  rw [e n,e (n+1),h]
  omega

lemma sigma_base_le (n : ℕ) : n ≤ sigma n := by
  unfold sigma
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma sigma_base_pair (n : ℕ) (hn : n ≠ 0) (hle : n ≤ 1000) :
    sigma n = ∑ d ∈ Finset.range 32,
      if d ∣ n then d + (if 31 < n / d then n / d else 0) else 0 := by
  have hsmall : (Finset.range 32).filter (fun d => d ∣ n) =
      n.divisors.filter (fun d => d ≤ 31) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,hn⟩, by omega⟩, fun h => ⟨by omega, h.1.1⟩⟩
  unfold sigma
  calc
    (∑ d ∈ n.divisors, d) =
        (∑ d ∈ n.divisors, if d ≤ 31 then d else 0) +
          (∑ d ∈ n.divisors, if 31 < d then d else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : d ≤ 31
      · simp [h, not_lt_of_ge h]
      · simp [h, lt_of_not_ge h]
    _ = ∑ d ∈ n.divisors, ((if d ≤ 31 then d else 0) +
        (if 31 < n / d then n / d else 0)) := by
      rw [Finset.sum_add_distrib, Nat.sum_div_divisors n (fun d => if 31 < d then d else 0)]
    _ = ∑ d ∈ Finset.range 32,
        if d ∣ n then d + (if 31 < n / d then n / d else 0) else 0 := by
      rw [← Finset.sum_filter, hsmall, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : d ≤ 31
      · simp [h]
      · have hq : n / d ≤ 31 := by
          by_contra! hq
          have hm : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hb : 32 * 32 ≤ d * (n / d) := Nat.mul_le_mul (by omega) (by omega)
          omega
        simp [h, not_lt_of_ge hq]

-- Check the paired sum in blocks so each kernel computation is small.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
lemma sigma_base_blocks (q : Fin 16) :
    ∀ r : Fin 64, (∑ d ∈ Finset.range 32,
      if d ∣ q.val * 64 + r.val then
        d + (if 31 < (q.val * 64 + r.val) / d then (q.val * 64 + r.val) / d else 0)
      else 0) ≠ 1000 := by
  fin_cases q <;> decide +kernel

lemma sigma_base_three_empty :
    {x : ℕ | 1 ≤ x ∧ sigma x = 10 ^ 3} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  change 1 ≤ x ∧ sigma x = 1000 at hx
  have hle : x ≤ 1000 := (sigma_base_le x).trans hx.2.le
  have hb := sigma_base_blocks ⟨x / 64, by omega⟩ ⟨x % 64, by omega⟩
  change (∑ d ∈ Finset.range 32,
    if d ∣ x / 64 * 64 + x % 64 then
      d + (if 31 < (x / 64 * 64 + x % 64) / d then (x / 64 * 64 + x % 64) / d else 0)
    else 0) ≠ 1000 at hb
  have he : x / 64 * 64 + x % 64 = x := by omega
  rw [he, ← sigma_base_pair x (by omega) hle] at hb
  exact hb hx.2

lemma sigma_base_four_witness : sigma 8743 = 10 ^ 4 := by
  have hc : Nat.Coprime 7 1249 := by decide
  have hp : Nat.Prime 7 := by decide +kernel
  have hq : Nat.Prime 1249 := by decide +kernel
  change (∑ d ∈ (7 * 1249 : ℕ).divisors, d) = 10 ^ 4
  rw [hc.sum_divisors_mul, hp.divisors, hq.divisors]
  norm_num [Finset.sum_insert, Finset.mem_singleton]

lemma base_step : a 3 < a 4 := by
  unfold a
  rw [sigma_base_three_empty, Set.ncard_empty]
  have hs : {x : ℕ | 1 ≤ x ∧ sigma x = 10 ^ 4}.Finite := by
    refine (Set.finite_Iic (10 ^ 4 : ℕ)).subset ?_
    intro x hx
    change 1 ≤ x ∧ sigma x = 10 ^ 4 at hx
    exact (sigma_base_le x).trans hx.2.le
  exact (Set.ncard_pos hs).mpr ⟨8743, by decide, sigma_base_four_witness⟩

/-- Weak growth for the solutions not divisible by three. Equality occurs
at the transition from six to seven in the initial data. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    {m : ℕ | 1 ≤ m ∧ ¬ 3 ∣ m ∧ sigma m = 10^n}.ncard ≤
    {m : ℕ | 1 ≤ m ∧ ¬ 3 ∣ m ∧ sigma m = 10^(n+1)}.ncard

/-- Strict growth of the shifted three-free counts between rows two apart.
The omitted case n = 3 would have both sides empty. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    {m : ℕ | 1 ≤ m ∧ ¬ 3 ∣ m ∧ 40 * sigma m = 10^n}.ncard <
    {m : ℕ | 1 ≤ m ∧ ¬ 3 ∣ m ∧ 4 * sigma m = 10^(n+1)}.ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110078.main := by
  intro h₁ h₂ n hn
  by_cases h : n = 3
  · subst n
    exact base_step
  have hn' : 4 ≤ n := by omega
  apply (cancel n).mpr
  exact Nat.add_lt_add_of_le_of_lt (by simpa only [one_mul] using h₁ n hn') (h₂ n hn')

end OMA.R_oeis_a110078_R1
