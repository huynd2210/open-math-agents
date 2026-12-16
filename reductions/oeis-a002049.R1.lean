import OMAStatements.S_oeis_a002049

/-!
# Andrews' partial sums from sparse estimates for segmented numbers

Source: https://oeis.org/A002049 and https://oeis.org/A002048
Credit: @huynd2210

It is enough to prove the upper and lower growth bounds for individual
segmented numbers at square indices. Strict increase fills the gaps. The
first difference of the proposed asymptotic has the required scale, so
the bounds on that scale can be summed with a fixed additive error.
-/

open Filter Topology

namespace OMA.R_oeis_a002049_R1

/- If v/u tends to one and u tends to infinity, taking logs preserves the ratio.
   This will be applied twice, both to the square-index comparison and to
   the discrete derivative of the proposed asymptotic. -/
lemma log_ratio {u v : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hv : Tendsto v atTop atTop)
    (h : Tendsto (fun n => v n / u n) atTop (𝓝 1)) :
    Tendsto (fun n => Real.log (v n) / Real.log (u n)) atTop (𝓝 1) := by
  have hc := (Real.continuousAt_log (one_ne_zero : (1:ℝ) ≠ 0)).tendsto.comp h
  have h0 := hc.div_atTop (Real.tendsto_log_atTop.comp hu)
  have ht := h0.const_add 1
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hu.eventually_gt_atTop 1, hv.eventually_gt_atTop 0] with n hn hm
  have up : 0 < u n := by linarith
  have lu := Real.log_pos hn
  change 1 + Real.log (v n / u n) / Real.log (u n) = _
  rw [Real.log_div hm.ne' up.ne']
  field_simp
  ring

lemma slow_log {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop atTop)
    (hm : ∀ᶠ n in atTop, u n ≤ u (n+1))
    (h : Tendsto (fun n : ℕ => (n:ℝ) * (u (n+1) / u n - 1)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n:ℝ) * (Real.log (u (n+1)) / Real.log (u n) - 1))
      atTop (𝓝 0) := by
  have hh := h.div_atTop (Real.tendsto_log_atTop.comp hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hu.eventually_gt_atTop 1,hm] with n hn hnm
    have hp := Real.log_pos hn
    exact mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr
      ((one_le_div hp).mpr (Real.log_le_log (by linarith) hnm)))
  · filter_upwards [hu.eventually_gt_atTop 1,hm] with n hn hnm
    have hp := Real.log_pos hn
    have hu0 : 0 < u n := by linarith
    have hv0 : 0 < u (n+1) := by linarith
    have he := Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
    rw [Real.log_div hv0.ne' hu0.ne'] at he
    change (n:ℝ) * (_ / Real.log (u n) - 1) ≤ _ / Real.log (u n)
    rw [div_sub_one hp.ne', ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)) hp.le
lemma nat_ratio :
    Tendsto (fun n : ℕ => ((n+1:ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have t := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  push_cast
  field_simp


lemma slow_factor :
    let L := fun n : ℕ => Real.log n / Real.log (Real.log n)
    Tendsto (fun n : ℕ => (n:ℝ) * (L (n+1) / L n - 1)) atTop (𝓝 0) := by
  let u := fun n : ℕ => Real.log n
  let v := fun n : ℕ => Real.log (u n)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop atTop := Real.tendsto_log_atTop.comp hn
  have hv : Tendsto v atTop atTop := Real.tendsto_log_atTop.comp hu
  have h1 : Tendsto (fun n : ℕ => (n:ℝ) * (((n+1:ℕ):ℝ) / n - 1)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hn.eventually_gt_atTop 0] with n hp
    push_cast
    field_simp
    ring
  have mu : ∀ᶠ n in atTop, u n ≤ u (n+1) := by
    filter_upwards [hn.eventually_gt_atTop 0] with n hp
    exact Real.log_le_log hp (by exact_mod_cast Nat.le_succ n)
  have su := slow_log hn (Eventually.of_forall fun n => by exact_mod_cast Nat.le_succ n) h1
  have sv := slow_log hu mu su
  have ht := log_ratio hn (hn.comp (tendsto_add_atTop_nat 1)) nat_ratio
  have tv := log_ratio hu (hu.comp (tendsto_add_atTop_nat 1)) ht
  have t := (su.sub sv).div tv one_ne_zero
  rw [sub_zero, zero_div] at t
  apply t.congr'
  filter_upwards [hu.eventually_gt_atTop 0, hv.eventually_gt_atTop 0,
    (hv.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 0] with n ha hb hc
  change 0 < v (n+1) at hc
  change ((n:ℝ) * (u (n+1) / u n - 1) - n * (v (n+1) / v n - 1)) / (v (n+1) / v n) =
    n * ((u (n+1) / v (n+1)) / (u n / v n) - 1)
  field_simp
  ring
lemma scale_ratio {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (h : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 1)) :
    let L := fun n : ℕ => Real.log n / Real.log (Real.log n)
    Tendsto (fun n => L (j n) / L n) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := Real.tendsto_log_atTop.comp hn
  have h1 := log_ratio hn (hn.comp hj) h
  have h2 := log_ratio hu (hu.comp hj) h1
  have ht := h1.div h2 one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [Function.comp_apply]
  rw [div_div_div_comm]
  rfl

lemma discrete_derivative :
    let L := fun n : ℕ => Real.log n / Real.log (Real.log n)
    let F := fun n : ℕ => (1/2:ℝ) * n^2 * L n
    Tendsto (fun n => (F (n+1) - F n) / ((n:ℝ) * L n)) atTop (𝓝 1) := by
  let L := fun n : ℕ => Real.log n / Real.log (Real.log n)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := Real.tendsto_log_atTop.comp hn
  have hv := Real.tendsto_log_atTop.comp hu
  have h1 := scale_ratio (tendsto_add_atTop_nat 1) nat_ratio
  have h2 := ((tendsto_const_nhds (x := (1/2:ℝ))).div_atTop hn).const_add 1
  have h3 := (h2.mul h1).add (slow_factor.const_mul (1/2:ℝ))
  rw [add_zero, one_mul, mul_zero, add_zero] at h3
  apply h3.congr'
  filter_upwards [hn.eventually_gt_atTop 0, hu.eventually_gt_atTop 0,
    hv.eventually_gt_atTop 0] with n hn0 hu0 hv0
  have hL : 0 < L n := div_pos hu0 hv0
  change (1 + 1/2/(n:ℝ)) * (L (n+1) / L n) + 1/2 * (n * (L (n+1) / L n - 1)) =
    (1/2 * ((n+1:ℕ):ℝ)^2 * L (n+1) - 1/2 * (n:ℝ)^2 * L n) / (n * L n)
  push_cast
  field_simp
  ring

/- A discrete comparison principle. An eventual inequality on
increments can lose a fixed additive constant, which disappears
on division by an unbounded scale. -/
lemma sum_transfer {s F : ℕ → ℝ} (hF : Tendsto F atTop atTop)
    (hd : ∀ᶠ n in atTop, 0 < F (n+1) - F n)
    (h : Tendsto (fun n => s n / (F (n+1) - F n)) atTop (𝓝 1)) :
    Tendsto (fun n => (∑ k ∈ Finset.range n, s k) / F n) atTop (𝓝 1) := by
  let S := fun n => ∑ k ∈ Finset.range n, s k
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.eventually_const_lt hb).and hd)
    let C := S N - b * F N
    have low (n : ℕ) (hn : N ≤ n) : b * F n + C ≤ S n := by
      induction n, hn using Nat.le_induction with
      | base => unfold C; linarith
      | succ k hk ih =>
        have e := (lt_div_iff₀ (hN k hk).2).mp (hN k hk).1
        change b * F (k+1) + C ≤ ∑ j ∈ Finset.range (k+1), s j
        rw [Finset.sum_range_succ]
        change b * F (k+1) + C ≤ S k + s k
        linarith
    have ht := ((tendsto_const_nhds (x := C)).div_atTop hF).const_add b
    rw [add_zero] at ht
    filter_upwards [ht.eventually_const_lt hab, eventually_ge_atTop N,
      hF.eventually_gt_atTop 0] with n he hn hp
    apply lt_of_lt_of_le he
    rw [← mul_div_cancel_right₀ b hp.ne', ← add_div]
    exact div_le_div_of_nonneg_right (low n hn) hp.le
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.eventually_lt_const hb).and hd)
    let C := S N - b * F N
    have upper (n : ℕ) (hn : N ≤ n) : S n ≤ b * F n + C := by
      induction n, hn using Nat.le_induction with
      | base => unfold C; linarith
      | succ k hk ih =>
        have e := (div_lt_iff₀ (hN k hk).2).mp (hN k hk).1
        change (∑ j ∈ Finset.range (k+1), s j) ≤ b * F (k+1) + C
        rw [Finset.sum_range_succ]
        change S k + s k ≤ b * F (k+1) + C
        linarith
    have ht := ((tendsto_const_nhds (x := C)).div_atTop hF).const_add b
    rw [add_zero] at ht
    filter_upwards [ht.eventually_lt_const hba, eventually_ge_atTop N,
      hF.eventually_gt_atTop 0] with n he hn hp
    apply lt_of_le_of_lt _ he
    rw [← mul_div_cancel_right₀ b hp.ne', ← add_div]
    exact div_le_div_of_nonneg_right (upper n hn) hp.le

lemma sqrt_infty : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_ge_atTop (m*m)] with n hn
  exact Nat.le_sqrt.mpr hn

lemma square_ratios :
    Tendsto (fun n : ℕ => ((n.sqrt : ℝ)^2) / n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => ((n.sqrt : ℝ)+1)^2 / n) atTop (𝓝 1) := by
  have ht := (nat_ratio.comp sqrt_infty).pow 2
  rw [one_pow] at ht
  have he : ∀ᶠ n : ℕ in atTop, 0 < (n.sqrt:ℝ) ∧ 0 < (n:ℝ) ∧
      (n.sqrt:ℝ)^2 ≤ n ∧ (n:ℝ) < ((n.sqrt:ℝ)+1)^2 := by
    filter_upwards [sqrt_infty.eventually_gt_atTop 0, eventually_gt_atTop (0:ℕ)] with n hs hn
    refine ⟨by exact_mod_cast hs, by exact_mod_cast hn, ?_, ?_⟩
    · exact_mod_cast Nat.le_sqrt'.mp (le_refl n.sqrt)
    · exact_mod_cast Nat.lt_succ_sqrt' n
  constructor
  · have hh := ht.inv₀ one_ne_zero
    rw [inv_one] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
    · filter_upwards [he] with n hn
      change ((((n.sqrt+1:ℕ):ℝ) / n.sqrt)^2)⁻¹ ≤ _
      push_cast
      rw [← inv_pow, inv_div, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hn.2.1 hn.2.2.2.le
    · filter_upwards [he] with n hn
      exact (div_le_one hn.2.1).mpr hn.2.2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [he] with n hn
      exact (one_le_div hn.2.1).mpr hn.2.2.2.le
    · filter_upwards [he] with n hn
      change _ ≤ (((n.sqrt+1:ℕ):ℝ) / n.sqrt)^2
      push_cast
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hn.1) hn.2.2.1

lemma adjacent_scale {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (h : Tendsto (fun n => (j n : ℝ) / n) atTop (𝓝 1)) :
    let M := fun n : ℕ => (n:ℝ) * (Real.log n / Real.log (Real.log n))
    Tendsto (fun n => M (j n) / M n) atTop (𝓝 1) := by
  have t := h.mul (scale_ratio hj h)
  rw [one_mul] at t
  apply t.congr'
  filter_upwards with n
  exact div_mul_div_comm _ _ _ _

open OMA.S_oeis_a002049

lemma segmented_increasing {s : ℕ → ℕ} (hs : IsSegmented s) : StrictMono s := by
  apply strictMono_nat_of_lt_succ
  intro n
  let T := ∑ k ∈ Finset.range (n+1), s k
  have hex : {m : ℕ | s n < m ∧ ∀ i j, i < j → j ≤ n → blockSum s i j ≠ m}.Nonempty := by
    refine ⟨s n + T + 1, by omega, ?_⟩
    intro i j _ hj
    have hl : blockSum s i j ≤ T := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hk).2.trans hj))
      · intros; exact Nat.zero_le _
    omega
  rw [hs.2 n]
  exact (Nat.sInf_mem hex).1

/-- Only upper bounds at squares, with a threshold depending on the constant. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, IsSegmented s → ∀ c : ℝ, 1 < c →
    ∀ᶠ m : ℕ in atTop, (s (m^2) : ℝ) <
      c * (((m^2 : ℕ):ℝ) * (Real.log (m^2 : ℕ) / Real.log (Real.log (m^2 : ℕ))))

/-- Only lower bounds at squares. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, IsSegmented s → ∀ c : ℝ, c < 1 →
    ∀ᶠ m : ℕ in atTop, c * (((m^2 : ℕ):ℝ) *
      (Real.log (m^2 : ℕ) / Real.log (Real.log (m^2 : ℕ)))) < (s (m^2) : ℝ)

lemma term_limit (up : H1) (lo : H2) {s : ℕ → ℕ} (hs : IsSegmented s) :
    let M := fun n : ℕ => (n:ℝ) * (Real.log n / Real.log (Real.log n))
    Tendsto (fun n => (s n : ℝ) / M n) atTop (𝓝 1) := by
  let M := fun n : ℕ => (n:ℝ) * (Real.log n / Real.log (Real.log n))
  have hm := (segmented_increasing hs).monotone
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := Real.tendsto_log_atTop.comp hn
  have hv := Real.tendsto_log_atTop.comp hu
  have hp : ∀ᶠ n in atTop, 0 < M n := by
    filter_upwards [hn.eventually_gt_atTop 0, hu.eventually_gt_atTop 0,
      hv.eventually_gt_atTop 0] with n a b c
    exact mul_pos a (div_pos b c)
  have sq : Tendsto (fun k : ℕ => k^2) atTop atTop := by
    refine tendsto_atTop_mono (fun k => Nat.le_self_pow (by decide : 2 ≠ 0) k) tendsto_id
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    have ht := adjacent_scale (j := fun n : ℕ => n.sqrt ^ 2) (sq.comp sqrt_infty)
      (by simpa only [Nat.cast_pow] using square_ratios.1)
    have ht' := ht.const_mul b
    rw [mul_one] at ht'
    filter_upwards [hp, ht'.eventually_const_lt hab, sqrt_infty.eventually (lo s hs b hb)]
      with n hpos he hl
    have hm' : (s (n.sqrt^2) : ℝ) ≤ s n := by
      exact_mod_cast hm (Nat.le_sqrt'.mp (le_refl n.sqrt))
    change a < b * (M (n.sqrt^2) / M n) at he
    rw [← mul_div_assoc] at he
    exact he.trans (div_lt_div_of_pos_right (lt_of_lt_of_le hl hm') hpos)
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    have top := (tendsto_add_atTop_nat 1).comp sqrt_infty
    have ht := adjacent_scale (j := fun n : ℕ => (n.sqrt+1)^2) (sq.comp top)
      (by simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using square_ratios.2)
    have ht' := ht.const_mul b
    rw [mul_one] at ht'
    filter_upwards [hp, ht'.eventually_lt_const hba, top.eventually (up s hs b hb)]
      with n hpos he hl
    have hm' : (s n : ℝ) ≤ s ((n.sqrt+1)^2) := by
      exact_mod_cast hm (Nat.lt_succ_sqrt' n).le
    change b * (M ((n.sqrt+1)^2) / M n) < a at he
    rw [← mul_div_assoc] at he
    exact lt_trans (div_lt_div_of_pos_right (lt_of_le_of_lt hm' hl) hpos) he

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002049.main := by
  intro up lo s hs
  let L := fun n : ℕ => Real.log n / Real.log (Real.log n)
  let M := fun n : ℕ => (n:ℝ) * L n
  let F := fun n : ℕ => (1/2:ℝ) * (n:ℝ)^2 * L n
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := Real.tendsto_log_atTop.comp hn
  have hv := Real.tendsto_log_atTop.comp hu
  have hL : ∀ᶠ n in atTop, 1 ≤ L n := by
    filter_upwards [hu.eventually_gt_atTop 0, hv.eventually_gt_atTop 0] with n a b
    apply (one_le_div b).mpr
    exact (Real.log_le_sub_one_of_pos a).trans (sub_le_self _ zero_le_one)
  have hF : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hn
    filter_upwards [hL, hn.eventually_gt_atTop 2] with n hl h
    calc
      (n:ℝ) ≤ 1/2 * (n:ℝ)^2 := by nlinarith
      _ ≤ F n := le_mul_of_one_le_right (by positivity) hl
  have hp : ∀ᶠ n in atTop, 0 < M n := by
    filter_upwards [hL,hn.eventually_gt_atTop 0] with n hl hh
    exact mul_pos hh (lt_of_lt_of_le zero_lt_one hl)
  have hd : Tendsto (fun n => (F (n+1) - F n) / M n) atTop (𝓝 1) := discrete_derivative
  have hpos : ∀ᶠ n in atTop, 0 < F (n+1) - F n := by
    filter_upwards [hp,hd.eventually_const_lt zero_lt_one] with n hn' he
    exact (div_pos_iff_of_pos_right hn').mp he
  have ht := (term_limit up lo hs).div hd one_ne_zero
  rw [div_one] at ht
  have h : Tendsto (fun n => (s n : ℝ) / (F (n+1) - F n)) atTop (𝓝 1) := by
    apply ht.congr'
    filter_upwards [hp] with n hmn
    change ((s n:ℝ) / M n) / ((F (n+1) - F n) / M n) = _
    rw [div_div_div_cancel_right₀ hmn.ne']
  have result := sum_transfer hF hpos h
  simpa only [F, L, Nat.cast_sum, mul_div_assoc] using result

end OMA.R_oeis_a002049_R1
