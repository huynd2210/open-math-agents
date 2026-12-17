import OMAStatements.S_oeis_a359737
import Mathlib

/-!
A missing term of positive distance forces an interval of omitted terms
whose length is proportional to the scale. This holds at every sufficiently
large scale. In contrast, the zero-distance fiber is sparse.

The preliminary Fibonacci and decimal lemmas and the greedy argument in
prefix_cut are adapted from @anywheredoor's checked desk notes 864930
through 864944. The proof uses local finite lists in place of auxiliary
definitions. See also @Ho2ru's notes 2680619 and 2680918 on the distinction
between occurrences within a word and occurrences at a boundary.
-/

namespace OMA.R_oeis_a359737_R1
open OMA.S_oeis_a359737

private theorem fibDist_min (m k : ℕ) :
    fibDist m ≤ ((Nat.fib k : ℤ) - (m : ℤ)).natAbs :=
  @Nat.sInf_le ({t | ∃ k : ℕ, ((Nat.fib k : ℤ) - (m : ℤ)).natAbs = t} : Set ℕ) _ ⟨k, rfl⟩

theorem fibDist_attains (m : ℕ) :
    ∃ k : ℕ, ((Nat.fib k : ℤ) - (m : ℤ)).natAbs = fibDist m :=
  @Nat.sInf_mem ({t | ∃ k : ℕ, ((Nat.fib k : ℤ) - (m : ℤ)).natAbs = t} : Set ℕ) ⟨_, 0, rfl⟩

theorem fibDist_le_self (m : ℕ) : fibDist m ≤ m := by
  simpa using fibDist_min m 0

theorem fibDist_lt_self {m : ℕ} (hm : 0 < m) : fibDist m < m := by
  have h := fibDist_min m 1
  rw [Nat.fib_one, Int.natAbs_natCast_sub_natCast_of_le hm] at h
  omega

theorem fibDist_at_fib_plus (k t : ℕ) (ht : 2*t ≤ Nat.fib k) :
    fibDist (Nat.fib (k+1)+t) = t := by
  let x := Nat.fib (k+1)+t
  have hF : Nat.fib (k+1) ≤ x := by dsimp [x]; omega
  change fibDist x = t
  refine le_antisymm ?_ ?_
  · have h := fibDist_min x (k+1)
    rw [Int.natAbs_natCast_sub_natCast_of_le hF] at h
    exact h.trans (by dsimp [x]; omega)
  · obtain ⟨j, hj⟩ := fibDist_attains x
    by_cases hlow : j ≤ k+1
    · have hh := Nat.fib_mono hlow
      rw [Int.natAbs_natCast_sub_natCast_of_le (hh.trans hF)] at hj
      dsimp [x] at *
      omega
    · have hh := Nat.fib_mono (show k+2 ≤ j by omega)
      rw [Nat.fib_add_two] at hh
      have hxj : x ≤ Nat.fib j := by
        dsimp [x]
        omega
      rw [Int.natAbs_natCast_sub_natCast_of_ge hxj] at hj
      dsimp [x] at *
      omega

theorem fibDist_fiber_unbounded (t B : ℕ) : ∃ m > B, fibDist m = t := by
  let k := B + 2*t + 6
  have hk : k ≤ Nat.fib k := Nat.le_fib_self (by dsimp [k]; omega)
  have hmono := Nat.fib_mono (Nat.le_succ k)
  exact ⟨Nat.fib (k+1)+t, by dsimp [k] at *; omega,
    fibDist_at_fib_plus k t (by dsimp [k] at *; omega)⟩

theorem fibDist_twelve : fibDist 12 = 1 := by
  have hle := fibDist_min 12 7
  rw [show Nat.fib 7 = 13 by decide, Int.natAbs_natCast_sub_natCast_of_ge (by decide)] at hle
  have hne : fibDist 12 ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := fibDist_attains 12
    have he : (Nat.fib j : ℤ) = 12 := by
      rw [h, Int.natAbs_eq_zero] at hj
      omega
    have hnat : Nat.fib j = 12 := by exact_mod_cast he
    by_cases hj6 : j ≤ 6
    · have hm := Nat.fib_mono hj6
      rw [hnat, show Nat.fib 6 = 8 by decide] at hm
      omega
    · have hm := Nat.fib_mono (show 7 ≤ j by omega)
      rw [hnat, show Nat.fib 7 = 13 by decide] at hm
      omega
  omega

theorem digs_nonempty (m : ℕ) : digs m ≠ [] := by
  by_cases hm : m = 0
  · simp [digs, hm]
  · simp [digs, hm, Nat.digits_eq_nil_iff_eq_zero]

theorem digs_positive_length (m : ℕ) : 0 < (digs m).length :=
  List.length_pos_iff.mpr (digs_nonempty m)

theorem digs_lt_ten {m d : ℕ} (hd : d ∈ digs m) : d < 10 := by
  by_cases hm : m = 0
  · simp [digs, hm] at hd
    omega
  · exact Nat.digits_lt_base (by decide) (by simpa [digs, hm] using hd)

theorem digs_single {m : ℕ} (hm : m < 10) : digs m = [m] := by
  by_cases hz : m = 0
  · simp [digs, hz]
  · simp [digs, hz, Nat.digits_of_lt 10 m hz hm]

theorem digs_mono_length {a b : ℕ} (hab : a ≤ b) :
    (digs a).length ≤ (digs b).length := by
  by_cases ha : a = 0
  · simpa [digs, ha] using Nat.succ_le_of_lt (digs_positive_length b)
  · have hb : b ≠ 0 := by omega
    simpa [digs, ha, hb] using Nat.le_length_digits_le 10 a b hab

theorem digs_injective : Function.Injective digs := by
  have hdecode (n : ℕ) : Nat.ofDigits 10 (digs n).reverse = n := by
    by_cases hn : n = 0
    · simp [digs, hn]
    · simp [digs, hn, Nat.ofDigits_digits]
  intro a b h
  rw [← hdecode a, ← hdecode b, h]


/- If x never appears then its distance cannot even be a prefix of
any sufficiently late distance word. -/
set_option maxHeartbeats 3200000 in
theorem prefix_cut : ∀ {f : ℕ → ℕ}, IsLexEarliest f → ∀ {x : ℕ}, x ∉ Set.range f →
    ∃ N : ℕ, ∀ n ≥ N, ¬ digs (fibDist x) <+: digs (fibDist (f n)) := by
  let leftWord (p : List ℕ) : List ℕ := p.flatMap digs

  let rightWord (p : List ℕ) : List ℕ :=
    p.flatMap fun x => digs (fibDist x)

  let buffer (p : List ℕ) : List ℕ :=
    (leftWord p).drop (rightWord p).length

  let inputs (f : ℕ → ℕ) (n : ℕ) : List ℕ := (List.range n).map f

  let Good (p : List ℕ) : Prop := p.Nodup ∧ rightWord p <+: leftWord p

  have left_word_inputs (f : ℕ → ℕ) (n : ℕ) : leftWord (inputs f n) = str f n := by
    simp [leftWord, inputs, str, List.flatMap_map]

  have right_word_inputs (f : ℕ → ℕ) (n : ℕ) :
      rightWord (inputs f n) = str (fun i => fibDist (f i)) n := by
    simp [rightWord, inputs, str, List.flatMap_map]

  have inputs_succ (f : ℕ → ℕ) (n : ℕ) : inputs f (n+1) = inputs f n ++ [f n] := by
    simp [inputs, List.range_succ]

  have inputs_prefix (f : ℕ → ℕ) {n m : ℕ} (hnm : n ≤ m) :
      inputs f n <+: inputs f m := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m _ ih => exact ih.trans (inputs_succ f m ▸ List.prefix_append _ _)

  have prefixes_compare {a b w : List ℕ} (ha : a <+: w) (hb : b <+: w)
      (h : a.length ≤ b.length) : a <+: b := by
    obtain ⟨tail, rfl⟩ := hb
    exact (List.isPrefix_append_of_length h).mp ha

  have right_word_le (p : List ℕ) : (rightWord p).length ≤ (leftWord p).length := by
    induction p with
    | nil => simp [rightWord, leftWord]
    | cons x p ih =>
      simp only [rightWord, leftWord, List.flatMap_cons, List.length_append] at ih ⊢
      exact Nat.add_le_add (digs_mono_length (fibDist_le_self x)) ih

  have right_word_min_length (p : List ℕ) : p.length ≤ (rightWord p).length := by
    induction p with
    | nil => simp [rightWord]
    | cons x p ih =>
      simp only [rightWord, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      have := digs_positive_length (fibDist x)
      omega

  have good_of_prefix {p q : List ℕ} (hpq : p <+: q) (hq : Good q) : Good p := by
    refine ⟨hq.1.sublist hpq.sublist, ?_⟩
    exact prefixes_compare ((hpq.flatMap _).trans hq.2) (hpq.flatMap _) (right_word_le p)

  have valid_iff_all_good (f : ℕ → ℕ) :
      Valid f ↔ ∀ n, Good (inputs f n) := by
    constructor
    · rintro ⟨hinj, _, hb⟩ n
      refine ⟨List.Nodup.map hinj List.nodup_range, ?_⟩
      obtain ⟨m, hm⟩ := hb n
      rw [← right_word_inputs, ← left_word_inputs] at hm
      exact prefixes_compare (hm.trans ((inputs_prefix f (le_max_right n m)).flatMap digs))
        ((inputs_prefix f (le_max_left n m)).flatMap digs) (right_word_le _)
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro i j hij
        let n := max i j + 1
        have hi : i ∈ List.range n := List.mem_range.mpr (Nat.lt_succ_of_le (le_max_left i j))
        have hj : j ∈ List.range n := List.mem_range.mpr (Nat.lt_succ_of_le (le_max_right i j))
        exact List.inj_on_of_nodup_map (h n).1 hi hj hij
      · intro n
        let m := max n (leftWord (inputs f n)).length
        have hlen : (leftWord (inputs f n)).length ≤ (rightWord (inputs f m)).length :=
          (le_max_right _ _).trans ((by simp [inputs] : m ≤ (inputs f m).length).trans
            (right_word_min_length _))
        refine ⟨m, ?_⟩
        rw [← left_word_inputs, ← right_word_inputs]
        exact prefixes_compare ((inputs_prefix f (le_max_left _ _)).flatMap digs) (h m).2 hlen
      · intro n
        exact ⟨n, by simpa only [left_word_inputs, right_word_inputs] using (h n).2⟩

  have buffer_identity {p : List ℕ} (h : Good p) :
      leftWord p = rightWord p ++ buffer p :=
    List.prefix_append_drop h.2

  have good_append_iff {p : List ℕ} (h : Good p) (x : ℕ) :
      Good (p ++ [x]) ↔ x ∉ p ∧ digs (fibDist x) <+: buffer p ++ digs x := by
    unfold Good
    rw [show rightWord (p ++ [x]) = rightWord p ++ digs (fibDist x) by simp [rightWord]]
    rw [show leftWord (p ++ [x]) = leftWord p ++ digs x by simp [leftWord]]
    rw [buffer_identity h, List.append_assoc, List.prefix_append_right_inj]
    simp [List.nodup_append', h.1]

  have eq_zero_of_same_word {p : List ℕ} (h : rightWord p = leftWord p) :
      ∀ x ∈ p, x = 0 := by
    induction p with
    | nil => simp
    | cons x p ih =>
      change digs (fibDist x) ++ rightWord p = digs x ++ leftWord p at h
      have hw := congrArg List.length h
      simp only [List.length_append] at hw
      have hhead : (digs (fibDist x)).length ≤ (digs x).length :=
        digs_mono_length (fibDist_le_self x)
      have htail := right_word_le p
      have hlen : (digs (fibDist x)).length = (digs x).length := by omega
      have hh := congrArg (List.take (digs x).length) h
      rw [← hlen] at hh
      have hx : digs (fibDist x) = digs x := by
        simpa [List.take_append_of_le_length, hlen] using hh
      have hdist := digs_injective hx
      have hzero : x = 0 := by
        by_contra hz
        exact (Nat.ne_of_lt (fibDist_lt_self (Nat.pos_of_ne_zero hz))) hdist
      rw [hx] at h
      have ht := List.append_cancel_left h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hzero
      · exact ih ht y hy

  have buffer_nonempty_of_good_two {p : List ℕ} (h : Good p) (hlen : 2 ≤ p.length) :
      buffer p ≠ [] := by
    intro he
    have hz : rightWord p = leftWord p := by simpa [he] using (buffer_identity h).symm
    cases p with
    | nil => simp at hlen
    | cons x p =>
      cases p with
      | nil => simp at hlen
      | cons y q =>
        have hx : x = 0 := eq_zero_of_same_word hz x (by simp)
        have hy : y = 0 := eq_zero_of_same_word hz y (by simp)
        have hn := h.1
        simp [hx, hy] at hn

  have buffer_head_digit {p : List ℕ} (h : Good p) (hn : buffer p ≠ []) :
      (buffer p).headD 0 < 10 ∧ [(buffer p).headD 0] <+: buffer p := by
    cases hb : buffer p with
    | nil => exact (hn hb).elim
    | cons d ds =>
      have hmem : d ∈ leftWord p := by
        rw [buffer_identity h, hb]
        exact List.mem_append_right _ (by simp)
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hmem
      exact ⟨digs_lt_ten hx, ⟨ds, rfl⟩⟩

  have buffer_append_length {p : List ℕ} {x : ℕ} (h : Good p) (hx : Good (p ++ [x])) :
      (buffer (p ++ [x])).length + (digs (fibDist x)).length =
        (buffer p).length + (digs x).length := by
    have h₀ := congrArg List.length (buffer_identity h)
    have h₁ := congrArg List.length (buffer_identity hx)
    simp only [List.length_append] at h₀
    simp only [leftWord, rightWord, List.flatMap_append, List.flatMap_singleton, List.length_append] at h₁
    change (leftWord p).length + (digs x).length =
      (rightWord p).length + (digs (fibDist x)).length + (buffer (p ++ [x])).length at h₁
    omega

  have good_has_extension {p : List ℕ} (h : Good p) :
      ∃ x, Good (p ++ [x]) := by
    cases hb : buffer p with
    | nil =>
      refine ⟨12, (good_append_iff h _).mpr ⟨?_, ?_⟩⟩
      · have h' : rightWord p = leftWord p := by simpa [hb] using (buffer_identity h).symm
        exact fun hm => by have := eq_zero_of_same_word h' 12 hm; omega
      · rw [fibDist_twelve, digs_single (by decide : 1 < 10), hb]
        exact ⟨[2], by decide⟩
    | cons d ds =>
      have hd : d < 10 := by
        have hmem : d ∈ leftWord p := by
          rw [buffer_identity h, hb]
          exact List.mem_append_right _ (by simp)
        obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hmem
        exact digs_lt_ten hx
      obtain ⟨x, hx, hdist⟩ := fibDist_fiber_unbounded d p.sum
      refine ⟨x, (good_append_iff h _).mpr ⟨fun hm => (Nat.not_le_of_gt hx) ?_, ?_⟩⟩
      · exact List.le_sum_of_mem hm
      · rw [hdist, digs_single hd, hb]
        exact ⟨ds ++ digs x, rfl⟩

  let nextInput (p : List ℕ) : ℕ := sInf {x | Good (p ++ [x])}

  have nextInput_good {p : List ℕ} (h : Good p) : Good (p ++ [nextInput p]) :=
    @Nat.sInf_mem {x | Good (p ++ [x])} (good_has_extension h)

  let grow (p : List ℕ) (n : ℕ) : List ℕ :=
    Nat.rec (motive := fun _ => List ℕ) p (fun _ q => q ++ [nextInput q]) n
  have grow_succ (p : List ℕ) (n : ℕ) :
      grow p (n+1) = grow p n ++ [nextInput (grow p n)] := rfl
  have grow_length (p : List ℕ) (k : ℕ) : (grow p k).length = p.length+k := by
    induction k with
    | zero => rfl
    | succ k ih => simp [grow_succ, ih, Nat.add_assoc]

  have grow_good {p : List ℕ} (hp : Good p) (k : ℕ) : Good (grow p k) := by
    induction k with
    | zero => exact hp
    | succ _ ih => exact nextInput_good ih

  have grow_prefix (p : List ℕ) {a b : ℕ} (h : a ≤ b) : grow p a <+: grow p b := by
    induction b, h using Nat.le_induction with
    | base => rfl
    | succ b _ ih => exact ih.trans (List.prefix_append (grow p b) _)

  let extend (p : List ℕ) (n : ℕ) : ℕ :=
    (grow p (n+1))[n]'(lt_of_lt_of_eq (by omega : n < p.length+(n+1)) (grow_length p (n+1)).symm)

  have extend_matches (p : List ℕ) (n i : ℕ) (hi : i < (grow p n).length) :
      extend p i = (grow p n)[i] := by
    unfold extend
    rcases le_total (i+1) n with h | h
    · exact (grow_prefix p h).getElem (lt_of_lt_of_eq (by omega : i < p.length+(i+1)) (grow_length p (i+1)).symm)
    · exact ((grow_prefix p h).getElem hi).symm

  have inputs_length (f : ℕ → ℕ) (n : ℕ) : (inputs f n).length = n := by
    simp [inputs]

  have inputs_get (f : ℕ → ℕ) {n i : ℕ} (hi : i < (inputs f n).length) :
      (inputs f n)[i] = f i := by simp [inputs]

  have inputs_extend (p : List ℕ) (n : ℕ) :
      inputs (extend p) (p.length+n) = grow p n := by
    refine List.ext_getElem (by rw [inputs_length, grow_length]) ?_
    intro i hi hg
    rw [inputs_get]
    exact extend_matches p n i hg

  have extend_valid {p : List ℕ} (hp : Good p) : Valid (extend p) := by
    refine (valid_iff_all_good _).mpr (fun n => ?_)
    have h := grow_good hp n
    rw [← inputs_extend p n] at h
    exact good_of_prefix (inputs_prefix _ (by omega)) h

  have good_extends_to_valid {p : List ℕ} (hp : Good p) :
      ∃ f, Valid f ∧ inputs f p.length = p := by
    refine ⟨extend p, extend_valid hp, ?_⟩
    exact inputs_extend p 0

  have lex_le_of_good_append {f : ℕ → ℕ} (hf : IsLexEarliest f) {n x : ℕ}
      (hx : Good (inputs f n ++ [x])) : f n ≤ x := by
    obtain ⟨g, hg, hpg⟩ := good_extends_to_valid hx
    simp only [List.length_append, inputs_length, List.length_singleton] at hpg
    have hprefix : inputs g n = inputs f n := by
      rw [inputs_succ] at hpg
      have ht := congrArg (List.take n) hpg
      simpa [List.take_append_of_le_length, inputs_length] using ht
    have htail : g n = x := by
      rw [inputs_succ, hprefix] at hpg
      simpa using List.append_cancel_left hpg
    rw [← htail]
    apply hf.2 g hg n
    intro i hi
    have hil : i < (inputs g n).length := by simpa [inputs_length] using hi
    have hir : i < (inputs f n).length := by simpa [inputs_length] using hi
    rw [← inputs_get g hil, ← inputs_get f hir]
    simp [hprefix]

  have lex_le_of_head_prefix {f : ℕ → ℕ} (hf : IsLexEarliest f) {n x : ℕ}
      (hx : x ∉ inputs f n) (hprefix : digs (fibDist x) <+: buffer (inputs f n)) :
      f n ≤ x := by
    exact lex_le_of_good_append hf ((good_append_iff
      ((valid_iff_all_good f).mp hf.1 n) x).mpr
      ⟨hx, hprefix.trans (List.prefix_append _ _)⟩)

  let RecurrentPrefix (f : ℕ → ℕ) (w : List ℕ) : Prop :=
    ∀ N : ℕ, ∃ n ≥ N, w <+: buffer (inputs f n)

  have used_of_recurrent_distance {f : ℕ → ℕ} (hf : IsLexEarliest f) {x : ℕ}
      (h : RecurrentPrefix f (digs (fibDist x))) : x ∈ Set.range f := by
    by_contra hx
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hf.1.1.nat_tendsto_atTop (x+1)
    obtain ⟨n, hn, hp⟩ := h N
    have hnot : x ∉ inputs f n := fun hm => by
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
      exact hx ⟨i, hi⟩
    have hlt := lex_le_of_head_prefix hf hnot hp
    have hgt := hN n hn
    omega

  have some_digit_recurrent {f : ℕ → ℕ} (hf : Valid f) :
      ∃ d < 10, RecurrentPrefix f [d] := by
    have hgood := (valid_iff_all_good f).mp hf
    have hn (i : ℕ) : buffer (inputs f (i+2)) ≠ [] :=
      buffer_nonempty_of_good_two (hgood (i+2)) (by rw [inputs_length]; omega)
    let head (i : ℕ) : Fin 10 := ⟨(buffer (inputs f (i+2))).headD 0,
      (buffer_head_digit (hgood (i+2)) (hn i)).1⟩
    obtain ⟨d, hd⟩ := Finite.exists_infinite_fiber head
    have unbounded := not_bddAbove_iff.mp (Set.Infinite.not_bddAbove
      (Set.infinite_coe_iff.mp hd))
    refine ⟨d, d.isLt, fun N => ?_⟩
    obtain ⟨i, hi, hlt⟩ := unbounded N
    have he : head i = d := hi
    have hp := (buffer_head_digit (hgood (i+2)) (hn i)).2
    change [(head i).val] <+: buffer (inputs f (i+2)) at hp
    exact ⟨i+2, by omega, he ▸ hp⟩

  have complete_distance_fiber {f : ℕ → ℕ} (hf : IsLexEarliest f) :
      ∃ d < 10, ∀ x : ℕ, fibDist x = d → x ∈ Set.range f := by
    obtain ⟨d, hd, hr⟩ := some_digit_recurrent hf.1
    refine ⟨d, hd, fun x hx => used_of_recurrent_distance hf ?_⟩
    simpa only [hx, digs_single hd] using hr

  have buffer_length_monotone {f : ℕ → ℕ} (hf : Valid f) :
      Monotone fun n => (buffer (inputs f n)).length := by
    apply monotone_nat_of_le_succ
    intro n
    have hgood := (valid_iff_all_good f).mp hf
    have hn := hgood (n+1)
    rw [inputs_succ] at hn
    have h := buffer_append_length (hgood n) hn
    rw [← inputs_succ] at h
    have := digs_mono_length (fibDist_le_self (f n))
    omega

  have buffer_length_tends_to_infty {f : ℕ → ℕ} (hf : IsLexEarliest f) :
      ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ (buffer (inputs f n)).length := by
    intro B
    obtain ⟨d, hd, huse⟩ := complete_distance_fiber hf
    obtain ⟨x, hx, hdist⟩ := fibDist_fiber_unbounded d (10^(B+1))
    obtain ⟨i, hi⟩ := huse x hdist
    have hlong : B+1 < (digs x).length := by
      have hpos : x ≠ 0 := by
        have hp : 0 < (10 : ℕ)^(B+1) := by positivity
        omega
      simpa [digs, hpos] using
        (Nat.lt_digits_length_iff (b := 10) (by decide) x).mpr hx.le
    have hgood := (valid_iff_all_good f).mp hf.1
    have hs := hgood (i+1)
    rw [inputs_succ] at hs
    have h := buffer_append_length (hgood i) hs
    rw [← inputs_succ, hi, hdist, digs_single hd] at h
    simp only [List.length_singleton] at h
    refine ⟨i+1, fun n hn => ?_⟩
    have hm := buffer_length_monotone hf.1 hn
    dsimp only at hm
    omega

  have finite_after_missing_distance_prefix {f : ℕ → ℕ} (hf : IsLexEarliest f) {x : ℕ}
      (hx : x ∉ Set.range f) :
      ∃ N : ℕ, ∀ n ≥ N, ¬ digs (fibDist x) <+: digs (fibDist (f n)) := by
    have hr : ¬ RecurrentPrefix f (digs (fibDist x)) :=
      fun h => hx (used_of_recurrent_distance hf h)
    unfold RecurrentPrefix at hr
    push Not at hr
    obtain ⟨M, hM⟩ := hr
    obtain ⟨B, hB⟩ := buffer_length_tends_to_infty hf (digs (fibDist x)).length
    refine ⟨max M B, fun n hn hd => ?_⟩
    have hgood := (valid_iff_all_good f).mp hf.1
    have hs := hgood (n+1)
    rw [inputs_succ] at hs
    have hw := hd.trans (((good_append_iff (hgood n) (f n)).mp hs).2)
    have hw' := (List.isPrefix_append_of_length (hB n ((le_max_right _ _).trans hn))).mp hw
    exact hM n ((le_max_left _ _).trans hn) hw'

  intro f hf x hx
  exact finite_after_missing_distance_prefix hf hx

/-- A common center works simultaneously for the whole interval of
distances. Adapted from @anywheredoor's scale construction (note 864944). -/
theorem center (A : ℕ) (hA : 2 ≤ A) :
    ∃ F : ℕ, A < F ∧ F ≤ 2*A ∧ ∀ t : ℕ, 4*t ≤ A → fibDist (F+t) = t := by
  let s : Set ℕ := {k | A < Nat.fib k}
  let k := sInf s
  have hk : A < Nat.fib k :=
    @Nat.sInf_mem s ⟨A+6, lt_of_lt_of_le (by omega) (Nat.le_fib_self (by omega))⟩
  have h4 : 4 ≤ k := by
    by_contra! h
    have hsmall := Nat.fib_mono (show k ≤ 3 by omega)
    rw [show Nat.fib 3 = 2 by decide] at hsmall
    omega
  let j := k-2
  have hkj : k = j+2 := by dsimp [j]; omega
  have hprev : Nat.fib (j+1) ≤ A := by
    by_contra! h
    have hle : k ≤ j+1 := @Nat.sInf_le s (j+1) h
    omega
  have hlarge : A < Nat.fib j + Nat.fib (j+1) := by
    simpa only [hkj, Nat.fib_add_two] using hk
  have hmono : Nat.fib j ≤ Nat.fib (j+1) := Nat.fib_mono (by omega)
  refine ⟨Nat.fib (j+2), ?_, ?_, fun t ht => fibDist_at_fib_plus (j+1) t (by omega)⟩
  · rw [Nat.fib_add_two]; omega
  · rw [Nat.fib_add_two]; omega

private theorem scale (d A : ℕ) (hA : 4*(d+1) ≤ A) :
    ∃ k : ℕ, 4*(d+1)*10^k ≤ A ∧ A < 40*(d+1)*10^k := by
  let S : Set ℕ := {k | A < 4*(d+1)*10^k}
  have hs : S.Nonempty := by
    refine ⟨A,?_⟩
    change A < 4*(d+1)*10^A
    have hu : A < 2^A := Nat.lt_two_pow_self
    exact hu.trans_le ((Nat.pow_le_pow_left (by decide : 2 ≤ 10) A).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have ht : A < 4*(d+1)*10^(sInf S) := Nat.sInf_mem hs
  cases hk : sInf S with
  | zero => rw [hk,pow_zero,mul_one] at ht; omega
  | succ k =>
    refine ⟨k,?_,?_⟩
    · by_contra! h
      have hh : sInf S ≤ k := Nat.sInf_le (show k ∈ S from h)
      omega
    · rw [hk,pow_succ] at ht
      exact ht.trans_eq (by ring)

private theorem prefix_interval {b y k : ℕ} (hb : 0 < b)
    (hlo : 10^k*b ≤ y) (hhi : y < 10^k*b + 10^k) : digs b <+: digs y := by
  let r := y - 10^k*b
  have hr : r < 10^k := by unfold r; omega
  have hr' := (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr hr
  have hh := Nat.digits_append_zeroes_append_digits
    (n:=r) (k:=k - (Nat.digits 10 r).length) (by decide : 1 < 10) hb
  rw [Nat.add_sub_of_le hr',show r+10^k*b=y by unfold r; omega] at hh
  have hy : 0 < y := lt_of_lt_of_le (Nat.mul_pos (by positivity) hb) hlo
  rw [digs,if_neg hb.ne',digs,if_neg hy.ne',← hh,List.reverse_append]
  exact List.prefix_append _ _

/-- A single omitted value at distance d > 0 forces a missing interval
of length greater than A/(40(d+1)) inside every sufficiently large [A,3A]. -/
theorem holes {f : ℕ → ℕ} (hf : IsLexEarliest f) {x : ℕ}
    (hx : x ∉ Set.range f) (hd : 0 < fibDist x) :
    ∃ B : ℕ, ∀ A ≥ B, ∃ b w : ℕ, A ≤ b ∧ b+w ≤ 3*A ∧
      A < 40*(fibDist x+1)*w ∧ ∀ i : ℕ, ¬ (b ≤ f i ∧ f i < b+w) := by
  obtain ⟨N,hN⟩ := prefix_cut hf hx
  let d := fibDist x
  let L := (List.range N).map f
  refine ⟨4*(d+1)+L.sum,?_⟩
  intro A hA
  obtain ⟨F,hF,hF',hc⟩ := center A (by omega)
  obtain ⟨k,hk,hk'⟩ := scale d A (by omega)
  have he : 4*(10^k*d + 10^k) ≤ A := by
    rw [show 4*(10^k*d + 10^k) = 4*(d+1)*10^k by ring]
    exact hk
  refine ⟨F+10^k*d,10^k,by omega,by omega,hk',?_⟩
  rintro i ⟨hl,hu⟩
  have hn : N ≤ i := by
    by_contra! h
    have hm : f i ∈ L := List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩
    have hh := List.le_sum_of_mem hm
    omega
  have hdist : fibDist (f i) = f i - F := by
    simpa only [Nat.add_sub_of_le (by omega : F ≤ f i)] using hc (f i-F) (by omega)
  apply hN i hn
  rw [hdist]
  exact prefix_interval (k:=k) (b:=d) hd (by omega) (by omega)

/-- Zero distance is the unique exceptional case. Infinitely many hits
suffice to include every Fibonacci number. -/
theorem zero_class {f : ℕ → ℕ} (hf : IsLexEarliest f)
    (hz : ∀ N : ℕ, ∃ n ≥ N, fibDist (f n) = 0) {x : ℕ}
    (h : fibDist x = 0) : x ∈ Set.range f := by
  by_contra hx
  obtain ⟨N,hN⟩ := prefix_cut hf hx
  obtain ⟨n,hn,he⟩ := hz N
  exact hN n hn (by rw [h,he])

/-- Infinitely many terms are Fibonacci numbers. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsLexEarliest f → ∀ N : ℕ, ∃ n ≥ N, fibDist (f n) = 0

/-- At arbitrarily large scales the range meets every interval longer
than any prescribed positive fraction of the scale. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, IsLexEarliest f → ∀ K N : ℕ, ∃ A ≥ N,
    ∀ b w : ℕ, A ≤ b → b+w ≤ 3*A → A < K*w → ∃ i : ℕ, b ≤ f i ∧ f i < b+w

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359737.main := by
  intro h₁ h₂ f hf x
  by_cases hd : fibDist x = 0
  · exact zero_class hf (h₁ f hf) hd
  change x ∈ Set.range f
  by_contra hx
  obtain ⟨B,hB⟩ := holes hf hx (Nat.pos_of_ne_zero hd)
  obtain ⟨A,hA,h⟩ := h₂ f hf (40*(fibDist x+1)) B
  obtain ⟨b,w,hl,hu,hw,hn⟩ := hB A hA
  obtain ⟨i,hi⟩ := h b w hl hu hw
  exact hn i hi

end OMA.R_oeis_a359737_R1
