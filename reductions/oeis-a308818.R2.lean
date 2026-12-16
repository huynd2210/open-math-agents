import OMAStatements.S_oeis_a308818

/-!
# A two-event criterion for OEIS A308818

Credit: @huynd2210
Source: https://oeis.org/A308818
-- uses note #555453

The double-zero test for 4 is due to @thehalvo (note #555453, also used in
PR #274285). Here multiple hits of 4 are allowed. If one occurs, we aim to
exclude 9 instead. A first new occurrence of 5, 6, 7 or 9 after index 11
must use either one of six unordered index pairs from the prefix, or a
time when 4 was produced together with one of indices 0, 1, 2.
-/

namespace OMA.R_oeis_a308818_R2

/-- A double zero and a late lookup of a fixed prefix pair cannot coexist,
in either chronological order. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 →
    (∀ n : ℕ, 2 ≤ n → a n = a (a (n - 1) % n) + a (a (n - 2) % n)) →
    ∀ i : ℕ, 12 ≤ i → i ∣ a (i-1) → i ∣ a (i-2) →
    ∀ n : ℕ, 12 ≤ n → ∀ x y : ℕ,
    ((a (n-1) % n = x ∧ a (n-2) % n = y) ∨ (a (n-1) % n = y ∧ a (n-2) % n = x)) →
    ¬ ((x = 0 ∧ (y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 5)) ∨ (x = 1 ∧ (y = 1 ∨ y = 11)))

/-- A double-zero time cannot be referenced later alongside an index below 3. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 0 = 2 → a 1 = 3 →
    (∀ n : ℕ, 2 ≤ n → a n = a (a (n - 1) % n) + a (a (n - 2) % n)) →
    ∀ i : ℕ, 12 ≤ i → i ∣ a (i-1) → i ∣ a (i-2) →
    ∀ n : ℕ, i < n →
    ¬ ((a (n-1) % n = i ∧ a (n-2) % n < 3) ∨ (a (n-2) % n = i ∧ a (n-1) % n < 3))

variable {a : ℕ → ℕ} (h0 : a 0 = 2) (h1 : a 1 = 3)
    (hr : ∀ n : ℕ, 2 ≤ n → a n = a (a (n - 1) % n) + a (a (n - 2) % n))

include h0 h1 hr in
lemma initial_values (n : ℕ) (hn : n < 12) :
    a n ≠ 4 ∧ (a n = 5 → n = 2) ∧ (a n = 6 → n = 11) ∧
    (a n = 7 → n = 3 ∨ n = 5) ∧ a n ≠ 9 := by
  have h2 : a 2 = 5 := by rw [hr 2 (by decide)]; norm_num [h0, h1]
  have h3 : a 3 = 7 := by rw [hr 3 (by decide)]; norm_num [h0, h1, h2]
  have h4 : a 4 = 10 := by rw [hr 4 (by decide)]; norm_num [h1, h2, h3]
  have h5 : a 5 = 7 := by rw [hr 5 (by decide)]; norm_num [h0, h2, h3, h4]
  have h6 : a 6 = 13 := by rw [hr 6 (by decide)]; norm_num [h1, h4, h5]
  have h7 : a 7 = 15 := by rw [hr 7 (by decide)]; norm_num [h0, h5, h6]
  have h8 : a 8 = 22 := by rw [hr 8 (by decide)]; norm_num [h5, h6, h7]
  have h9 : a 9 = 23 := by rw [hr 9 (by decide)]; norm_num [h4, h6, h7, h8]
  have h10 : a 10 = 12 := by rw [hr 10 (by decide)]; norm_num [h2, h3, h8, h9]
  have h11 : a 11 = 6 := by rw [hr 11 (by decide)]; norm_num [h1, h9, h10]
  interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

include h0 h1 hr in
lemma lower (n : ℕ) : 2 ≤ a n ∧ (a n = 2 → n = 0) ∧ (a n = 3 → n = 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 2
    · interval_cases n <;> simp [h0, h1]
    have hx := (ih _ (Nat.mod_lt (a (n-1)) (by omega : 0 < n))).1
    have hy := (ih _ (Nat.mod_lt (a (n-2)) (by omega : 0 < n))).1
    rw [hr n (by omega)]
    omega

include h0 h1 hr in
lemma double_zero {i : ℕ} (hi : a i = 4) :
    12 ≤ i ∧ i ∣ a (i-1) ∧ i ∣ a (i-2) := by
  have h : 12 ≤ i := le_of_not_gt fun e => (initial_values h0 h1 hr i e).1 hi
  obtain ⟨hl, hx, _⟩ := lower h0 h1 hr (a (i-1) % i)
  obtain ⟨hr', hy, _⟩ := lower h0 h1 hr (a (i-2) % i)
  rw [hr i (by omega)] at hi
  exact ⟨h, Nat.dvd_of_mod_eq_zero (hx (by omega)), Nat.dvd_of_mod_eq_zero (hy (by omega))⟩


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308818.main := by
  intro fixed moving a h0 h1 hr
  by_cases hit : ∃ i, a i = 4
  · obtain ⟨i, hi⟩ := hit
    obtain ⟨hil, hi1, hi2⟩ := double_zero h0 h1 hr hi
    have ban := fixed a h0 h1 hr i hil hi1 hi2
    have step (n : ℕ) :
        (a n = 5 → n = 2) ∧ (a n = 6 → n = 11) ∧
        (a n = 7 → n = 3 ∨ n = 5) ∧ a n ≠ 9 := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases hn : n < 12
        · exact (initial_values h0 h1 hr n hn).2
        have avoid (x y : ℕ) (hx : x < n) (hy : y < n)
            (he : (a (n-1) % n = x ∧ a (n-2) % n = y) ∨
              (a (n-1) % n = y ∧ a (n-2) % n = x))
            (hs : a x ≤ a y) :
            a x + a y ≠ 5 ∧ a x + a y ≠ 6 ∧ a x + a y ≠ 7 ∧ a x + a y ≠ 9 := by
          have b := ban n (by omega) x y he
          obtain ⟨lx, x2, x3⟩ := lower h0 h1 hr x
          obtain ⟨ly, y2, y3⟩ := lower h0 h1 hr y
          obtain ⟨y5, y6, y7, _⟩ := ih y hy
          have block (j k : ℕ) (hj : j < n) (hj4 : a j = 4)
              (e : (a (n-1) % n = j ∧ a (n-2) % n = k) ∨
                (a (n-1) % n = k ∧ a (n-2) % n = j)) : 3 ≤ k := by
            obtain ⟨jl,j1,j2⟩ := double_zero h0 h1 hr hj4
            have m := moving a h0 h1 hr j jl j1 j2 n hj
            omega
          have b1 (h : a x = 4) := block x y hx h he
          have b2 (h : a y = 4) := block y x hy h he.symm
          by_cases h : a x = 2
          · specialize x2 h
            omega
          by_cases h' : a x = 3
          · specialize x3 h'
            omega
          omega
        let u := a (n-1) % n
        let v := a (n-2) % n
        have hu : u < n := Nat.mod_lt _ (by omega)
        have hv : v < n := Nat.mod_lt _ (by omega)
        have sum : a n = a u + a v := hr n (by omega)
        rcases le_total (a u) (a v) with h | h
        · have := avoid u v hu hv (.inl ⟨rfl,rfl⟩) h
          omega
        · have := avoid v u hv hu (.inr ⟨rfl,rfl⟩) h
          omega
    exact ⟨9, by decide, fun n => (step n).2.2.2⟩
  · exact ⟨4, by decide, fun n h => hit ⟨n,h⟩⟩

end OMA.R_oeis_a308818_R2
