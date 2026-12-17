import OMAStatements.S_oeis_a267414
import Mathlib

/-!
# Three nonnegative cubes for factorials
Source: https://oeis.org/A267414, Conjecture II
Credit: @huynd2210

We first show that for every positive modulus and every multiple of 9,
the corresponding congruence in three cubes is soluble. This is only
a local statement. At primes we count cube residues by Cauchy–Davenport.
The lift at 3 starts modulo 9 and changes a unit one digit earlier.
-/

namespace OMA.R_oeis_a267414_R1

open OMA.S_oeis_a267414 Finset
open scoped Pointwise

theorem three_cubes_field {p : ℕ} (hp : p.Prime) (a : ZMod p) :
    ∃ x y z : ZMod p, x^3 + y^3 + z^3 = a := by
  let : Fact p.Prime := ⟨hp⟩
  let S : Finset (ZMod p) := univ.image (fun x => x^3)
  have hz : (0 : ZMod p) ∈ S := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  have hs : S.Nonempty := ⟨0,hz⟩
  let R := fun x : ZMod p => (Polynomial.nthRoots 3 x).toFinset
  have hsub : (univ : Finset (ZMod p)).erase 0 ⊆ (S.erase 0).biUnion R := by
    intro x hx
    refine mem_biUnion.mpr ⟨x^3, mem_erase.mpr ⟨pow_ne_zero _ (mem_erase.mp hx).1,
      mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩, ?_⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots (by decide : 0 < 3)).mpr rfl)
  have hcard : p - 1 ≤ (S.card - 1)*3 := by
    calc
      _ = ((univ : Finset (ZMod p)).erase 0).card := by
        rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
      _ ≤ _ := card_le_card hsub
      _ ≤ ∑ t ∈ S.erase 0, (R t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ S.erase 0, 3 := sum_le_sum fun t _ =>
        (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
      _ = _ := by rw [sum_const, smul_eq_mul, card_erase_of_mem hz]
  have h₁ := ZMod.cauchy_davenport hp hs hs
  have h₂ := ZMod.cauchy_davenport hp (hs.add hs) hs
  have he : (S + S + S) = univ := by
    apply eq_univ_of_card
    have hu := card_le_univ (S + S + S)
    rw [ZMod.card] at hu ⊢
    have := hp.two_le
    omega
  have ha : a ∈ S + S + S := he.symm ▸ mem_univ _
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_add.mp ha
  obtain ⟨d,hd,e,he',rfl⟩ := mem_add.mp hb
  obtain ⟨x,_,rfl⟩ := mem_image.mp hd
  obtain ⟨y,_,rfl⟩ := mem_image.mp he'
  obtain ⟨z,_,rfl⟩ := mem_image.mp hc
  exact ⟨x,y,z,rfl⟩

/-- Lift from cB to cBp. Use c=1 and q=3 for p≠3, and c=3 and q=1
for p=3. In both cases q is a unit and the shift is a multiple of B. -/
theorem lift_digit {p : ℕ} (hp : p.Prime) {N c q B x y z : ℤ}
    (hc : c*q = 3) (hq : (q : ZMod p) ≠ 0) (hB : (B : ZMod p) = 0)
    (hcb : c ∣ B) (hx : (x : ZMod p) ≠ 0)
    (h : c*B ∣ x^3 + y^3 + z^3 - N) :
    ∃ x' : ℤ, (x' : ZMod p) ≠ 0 ∧ c*(B*p) ∣ x'^3 + y^3 + z^3 - N := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := h
  obtain ⟨b,hb⟩ := hcb
  let A : ZMod p := q * (x : ZMod p)^2
  have ha : A ≠ 0 := mul_ne_zero hq (pow_ne_zero _ hx)
  let j : ℤ := ((-(t : ZMod p) / A).val : ℤ)
  have hj : (j : ZMod p) = -(t : ZMod p) / A := by simp [j]
  have hdiv : (p : ℤ) ∣ t + j*q*x^2 + B*(q*x*j^2 + b*j^3) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hB, zero_mul, add_zero, mul_assoc (j : ZMod p), hj]
    change (t : ZMod p) + (-(t : ZMod p) / A) * A = 0
    rw [div_mul_cancel₀ _ ha, add_neg_cancel]
  obtain ⟨u,hu⟩ := hdiv
  refine ⟨x+B*j, ?_, u, ?_⟩
  · push_cast
    simpa [hB] using hx
  · linear_combination ht + c*B*hu + (-B*j*x^2 - B^2*x*j^2)*hc + B^2*j^3*hb

theorem start_lift {p : ℕ} (hp : p.Prime) (N : ℤ) (hN : 9 ∣ N) :
    ∃ c q x y z : ℤ, c*q = 3 ∧ (q : ZMod p) ≠ 0 ∧ c ∣ (p : ℤ) ∧
      (x : ZMod p) ≠ 0 ∧ c*p ∣ x^3 + y^3 + z^3 - N := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h3 : p = 3
  · subst p
    refine ⟨3,1,1,-1,0,by norm_num,by simp,by norm_num,by simp,?_⟩
    norm_num
    exact hN
  have hunit : ((3 : ℤ) : ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 3 := by
      apply (ZMod.natCast_eq_zero_iff 3 p).mp
      simpa using he
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hd)
  have field_sol : ∃ x y z : ZMod p, x ≠ 0 ∧ x^3+y^3+z^3 = N := by
    by_cases hz : (N : ZMod p) = 0
    · exact ⟨1,-1,0,one_ne_zero,by rw [hz]; ring⟩
    obtain ⟨x,y,z,he⟩ := three_cubes_field hp (N : ZMod p)
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · have hn : z ≠ 0 := by intro h; apply hz; rw [← he, hx, hy, h]; ring
        exact ⟨z,x,y,hn,by rw [← he]; ring⟩
      · exact ⟨y,x,z,hy,by rw [← he]; ring⟩
    · exact ⟨x,y,z,hx,he⟩
  obtain ⟨x,y,z,hx,he⟩ := field_sol
  refine ⟨1,3,x.val,y.val,z.val,by norm_num,hunit,one_dvd _,by simpa using hx,?_⟩
  rw [one_mul, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using sub_eq_zero.mpr he

theorem prime_power {p : ℕ} (hp : p.Prime) (N : ℤ) (hN : 9 ∣ N) (k : ℕ) :
    ∃ x y z : ZMod (p^k), x^3+y^3+z^3 = N := by
  obtain ⟨c,q,x,y,z,hc,hq,hcp,hx,h⟩ := start_lift hp N hN
  have aux (i : ℕ) : ∃ u : ℤ, (u : ZMod p) ≠ 0 ∧
      c * (p : ℤ)^(i+1) ∣ u^3+y^3+z^3-N := by
    induction i with
    | zero => exact ⟨x,hx,by simpa using h⟩
    | succ i ih =>
      obtain ⟨u,hu,hd⟩ := ih
      rw [pow_succ (p : ℤ) (i+1)]
      exact lift_digit hp hc hq (by simp) (hcp.trans (dvd_pow_self _ (Nat.succ_ne_zero i))) hu hd
  obtain ⟨u,_,hu⟩ := aux k
  refine ⟨u,y,z,sub_eq_zero.mp ?_⟩
  have hd : ((p^k : ℕ) : ℤ) ∣ u^3+y^3+z^3-N := by
    push_cast
    exact dvd_trans (dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.le_succ k)) c) hu
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_pow] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd

theorem modular (N : ℤ) (hN : 9 ∣ N) (m : ℕ) (hm : 0 < m) :
    ∃ x y z : ZMod m, x^3+y^3+z^3 = N := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp => exact prime_power hp N hN k
  | coprime a b ha hb hcop ih jh =>
    obtain ⟨x,y,z,he⟩ := ih (by omega)
    obtain ⟨u,v,w,hf⟩ := jh (by omega)
    let e := ZMod.chineseRemainder hcop
    refine ⟨e.symm (x,u),e.symm (y,v),e.symm (z,w), e.injective ?_⟩
    simp only [map_add, map_pow, RingEquiv.apply_symm_apply, map_intCast]
    exact Prod.ext he hf

theorem factorial_local {k : ℕ} (hk : 13 < k) (m : ℕ) (hm : 0 < m) :
    ∃ x y z : ℕ, x < m ∧ y < m ∧ z < m ∧
      Nat.ModEq m (x^3+y^3+z^3) k.factorial := by
  let : NeZero m := ⟨hm.ne'⟩
  have h9 : (9 : ℤ) ∣ (k.factorial : ℤ) := by
    exact_mod_cast Nat.dvd_factorial (by decide : 0 < 9) (by omega : 9 ≤ k)
  obtain ⟨x,y,z,h⟩ := modular _ h9 m hm
  refine ⟨x.val,y.val,z.val,ZMod.val_lt _,ZMod.val_lt _,ZMod.val_lt _,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa using h

/- The displayed witnesses in OEIS A267414, sorted and checked here.
Source: https://oeis.org/A267414/internal, examples of Chai Wah Wu,
Altug Alkan and Bernard Landreau (2016–2023). -/
set_option maxHeartbeats 1600000 in
theorem verified {k : ℕ} (hk : 13 < k) (hle : k ≤ 80) : IsTerm k := by
  interval_cases k
  · exact ⟨135, 3153, 3822, by decide⟩
  · exact ⟨1092, 2040, 10908, by decide⟩
  · exact ⟨7644, 21192, 22212, by decide⟩
  · exact ⟨9984, 22848, 69984, by decide⟩
  · exact ⟨18900, 54060, 184080, by decide⟩
  · exact ⟨131040, 331200, 436320, by decide⟩
  · exact ⟨87490, 1034430, 1098440, by decide⟩
  · exact ⟨59850, 2072070, 3481380, by decide⟩
  · exact ⟨286272, 8168832, 8334144, by decide⟩
  · exact ⟨8255520, 10856160, 28848960, by decide⟩
  · exact ⟨8648640, 9918720, 85216320, by decide⟩
  · exact ⟨31449600, 194947200, 200592000, by decide⟩
  · exact ⟨133526400, 232377600, 729590400, by decide⟩
  · exact ⟨400579200, 697132800, 2188771200, by decide⟩
  · exact ⟨745516800, 3859430400, 6274195200, by decide⟩
  · exact ⟨6029402400, 7705152000, 20136664800, by decide⟩
  · exact ⟨24051081600, 35394105600, 59154883200, by decide⟩
  · exact ⟨63842385600, 74054736000, 196233710400, by decide⟩
  · exact ⟨19948723200, 392984524800, 587164032000, by decide⟩
  · exact ⟨757780531200, 1319649408000, 1812063052800, by decide⟩
  · exact ⟨2423348928000, 5068495555200, 5322645820800, by decide⟩
  · exact ⟨221937408000, 1100266675200, 21780043084800, by decide⟩
  · exact ⟨37944351244800, 43054819315200, 61932511872000, by decide⟩
  · exact ⟨24795996825600, 74281492454400, 237157683840000, by decide⟩
  · exact ⟨117664241587200, 120627079372800, 803958680448000, by decide⟩
  · exact ⟨863357752857600, 953842592102400, 2663078850432000, by decide⟩
  · exact ⟨2918729189376000, 5087164642560000, 8703942863616000, by decide⟩
  · exact ⟨7755318514944000, 8120284204032000, 31896357292800000, by decide⟩
  · exact ⟨33781805785728000, 87002517970368000, 89122911958080000, by decide⟩
  · exact ⟨122523857584128000, 202407941159424000, 369098064631296000, by decide⟩
  · exact ⟨259725052274688000, 793899570207744000, 1288734012453888000, by decide⟩
  · exact ⟨406827658382745600, 1201813420282675200, 4902359567603097600, by decide⟩
  · exact ⟨5577191426219212800, 6443840881904025600, 17169667908109516800, by decide⟩
  · exact ⟨12321320074256793600, 20307078211733913600, 62859559551447859200, by decide⟩
  · exact ⟨25537325843751321600, 149166695523144499200, 208609080169435545600, by decide⟩
  · exact ⟨247029110344912896000, 662061074870587392000, 671664000771219456000, by decide⟩
  · exact ⟨1299690649834536960000, 1575788569801205760000, 2896698799298304000000, by decide⟩
  · exact ⟨428071307793592320000, 9117812465538416640000, 9256160466097459200000, by decide⟩
  · exact ⟨4714930301540659200000, 30326925607072174080000, 37482600824578990080000, by decide⟩
  · exact ⟨14768160510292180992000, 18786201326150049792000, 162171341319623860224000, by decide⟩
  · exact ⟨314703105438452290560000, 335022509605704560640000, 545218231179130629120000, by decide⟩
  · exact ⟨1230901820453108643840000, 1511561473478381445120000, 1946744272579774187520000, by decide⟩
  · exact ⟨1539870961334538792960000, 4732343335270526976000000, 8440722823838300835840000, by decide⟩
  · exact ⟨2143437030275189096448000, 18952651629200785047552000, 32303499916146500321280000, by decide⟩
  · exact ⟨52226010170722243215360000, 102552481007618403041280000, 104144718055889686855680000, by decide⟩
  · exact ⟨104213060097975874805760000, 247419327579970911805440000, 496516081488480416563200000, by decide⟩
  · exact ⟨187526160279422365040640000, 945736839075280596664320000, 1954690295686184458321920000, by decide⟩
  · exact ⟨3511150067368879423488000, 5500819928796737985183744000, 6987261145735262954225664000, by decide⟩
  · exact ⟨12303713179773215087247360000, 19449735813987841779056640000, 28126020674003772660940800000, by decide⟩
  · exact ⟨49252742968526796125306880000, 86830960771932156207267840000, 106514918440099777554186240000, by decide⟩
  · exact ⟨197010971874107184501227520000, 347323843087728624829071360000, 426059673760399110216744960000, by decide⟩
  · exact ⟨656708896142403679243468800000, 1233646969650476271309619200000, 1825857768347463635450265600000, by decide⟩
  · exact ⟨383304147481048793646366720000, 4645292541653757960968601600000, 7629164545500731715435233280000, by decide⟩
  · exact ⟨3987806882839318432102809600000, 14753675466796017234670387200000, 32138800724565658662277939200000, by decide⟩
  · exact ⟨65491151303650959730645401600000, 74635666310379772757724364800000, 121268519043338230583014195200000, by decide⟩
  · exact ⟨217119306274746004582406553600000, 422815083063767403026566348800000, 440198819826578009858742681600000, by decide⟩
  · exact ⟨1267939232313822071989803417600000, 1684880479643468059918290124800000, 1727697134569562112035900620800000, by decide⟩
  · exact ⟨4179944826601729536159999590400000, 6619802079654886665835708416000000, 7869526037543841297006565785600000, by decide⟩
  · exact ⟨10167574949678977741805794099200000, 13437726338581697013357713817600000, 38654599603517743131172247961600000, by decide⟩
  · exact ⟨80774308520159270283270497894400000, 96869296261623898801464382586880000, 144769602970826932947390114693120000, by decide⟩
  · exact ⟨207722030872866958396078844313600000, 363407978539450964422332584755200000, 649373800890254088606178494873600000, by decide⟩
  · exact ⟨1070862876804260107568106602496000000, 2199783184771995658848232636416000000, 2347486647113944742227212238848000000, by decide⟩
  · exact ⟨2746796636906395254645335359488000000, 2762109848253646350901295382528000000, 12262054139494209011130556907520000000, by decide⟩
  · exact ⟨18679208068237422355741320413184000000, 31756770658228697228286202871808000000, 47421174895780818749100971655168000000, by decide⟩
  · exact ⟨108335094312749634096990256889856000000, 141193533844368458064892797124608000000, 193437233894764827340173357613056000000, by decide⟩
  · exact ⟨151955762572905091739065815367680000000, 551184446076431732583718393774080000000, 897795952124597047877074078334976000000, by decide⟩
  · exact ⟨1989394527958598219192394328571904000000, 2658759141945971588173630544019456000000, 3554290394480645556188266337402880000000, by decide⟩

/-- Cubes modulo 27 depend only on the argument modulo 9. -/
theorem cube_mod (x : ℕ) : x^3 % 27 = (x%9)^3 % 27 := by
  let r := x%9
  let q := x/9
  have he : x = r + 9*q := (Nat.mod_add_div x 9).symm
  have hh : x^3 = r^3 + 27*(r^2*q + 9*r*q^2 + 27*q^3) := by
    conv => lhs; rw [he]
    ring
  exact congrArg (· % 27) hh |>.trans (Nat.add_mul_mod_self_left _ _ _)

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1400000 in
private theorem residue_table : ∀ a b c : Fin 9,
    let x := a.val
    let y := b.val
    let z := c.val
    let s := x^3%27 + y^3%27 + z^3%27
    (s%27 = 0 →
      (x%3 = 0 ∧ y%3 = 0 ∧ z%3 = 0) ∨
      (x%3 ≠ 0 ∧ (x+y)%9 = 0 ∧ z%3 = 0) ∨
      (x%3 ≠ 0 ∧ (x+z)%9 = 0 ∧ y%3 = 0) ∨
      (y%3 ≠ 0 ∧ (y+z)%9 = 0 ∧ x%3 = 0)) ∧
    (s%9 = 0 →
      (x%3 = 0 ∧ y%3 = 0 ∧ z%3 = 0) ∨
      (x%3 ≠ 0 ∧ (x+y)%3 = 0 ∧ z%3 = 0) ∨
      (x%3 ≠ 0 ∧ (x+z)%3 = 0 ∧ y%3 = 0) ∨
      (y%3 ≠ 0 ∧ (y+z)%3 = 0 ∧ x%3 = 0)) := by
  decide +kernel

private theorem residue_cases (x y z : ℕ) (d : ℕ)
    (hd : d=3 ∨ d=9) (h : 3*d ∣ x^3+y^3+z^3) :
    (3 ∣ x ∧ 3 ∣ y ∧ 3 ∣ z) ∨
    (0 < x+y ∧ d ∣ x+y ∧ 3 ∣ z) ∨
    (0 < x+z ∧ d ∣ x+z ∧ 3 ∣ y) ∨
    (0 < y+z ∧ d ∣ y+z ∧ 3 ∣ x) := by
  have hh := residue_table ⟨x%9,by omega⟩ ⟨y%9,by omega⟩ ⟨z%9,by omega⟩
  dsimp only at hh
  rw [← cube_mod, ← cube_mod, ← cube_mod] at hh
  rcases hd with rfl|rfl
  · have hs := hh.2 (by omega)
    clear hh
    omega
  · have hs := hh.1 (by omega)
    clear hh
    omega

/-- Among three cubes summing to a positive multiple of 243, one may
choose the pair to have a positive sum of bases divisible by nine. -/
theorem arrange (x y z : ℕ) (hp : 0 < x^3+y^3+z^3)
    (h : 243 ∣ x^3+y^3+z^3) :
    ∃ a b c : ℕ, x^3+y^3+z^3 = a^3+b^3+c^3 ∧ 0 < a+b ∧ 9 ∣ a+b ∧ 3 ∣ c := by
  rcases residue_cases x y z 9 (Or.inr rfl) (by omega) with
    ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ | hxy | hxz | hyz
  · have hh : 9 ∣ a^3+b^3+c^3 := by
      obtain ⟨u,hu⟩ := h
      exact ⟨u, by nlinarith⟩
    have habc : 0 < a+b+c := by
      by_contra! hle
      simp [show a=0 by omega, show b=0 by omega, show c=0 by omega] at hp
    rcases residue_cases a b c 3 (Or.inl rfl) (by omega) with h0|h1|h2|h3
    · by_cases hab : 0 < a+b
      · exact ⟨3*a,3*b,3*c,rfl,by omega,by omega,by omega⟩
      · exact ⟨3*a,3*c,3*b,by ring,by omega,by omega,by omega⟩
    · exact ⟨3*a,3*b,3*c,rfl,by omega,by omega,by omega⟩
    · exact ⟨3*a,3*c,3*b,by ring,by omega,by omega,by omega⟩
    · exact ⟨3*b,3*c,3*a,by ring,by omega,by omega,by omega⟩
  · exact ⟨x,y,z,rfl,hxy⟩
  · exact ⟨x,z,y,by ring,hxz⟩
  · exact ⟨y,z,x,by ring,hyz⟩

private theorem sq_bit (x : ℕ) : x^2 % 2 = x%2 := by
  rw [Nat.pow_mod]
  have h : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases h with e|e <;> rw [e]

/- A two-variable test. The square is the squared difference of the
other two bases. Both the parity and the size of that difference follow
from the displayed conditions. -/
set_option maxHeartbeats 900000 in
theorem square_test {M : ℕ} (hm : 0 < M) (h9 : 9 ∣ M) :
    (∃ x y z : ℕ, 27*M = x^3+y^3+z^3) ↔
      ∃ u : ℕ, u^3 < M ∧ ∃ d ∈ (M-u^3).divisors,
        let q := (M-u^3)/d
        27*d^2 ≤ 4*q ∧ q ≤ 27*d^2 ∧ IsSquare (4*q-27*d^2) := by
  constructor
  · rintro ⟨x,y,z,he⟩
    obtain ⟨a,b,c,h,hpos,⟨d,hd⟩,⟨u,rfl⟩⟩ :=
      arrange x y z (by omega) (by omega)
    have hdp : 0 < d := by omega
    have ham : 4*a*b ≤ (a+b)^2 := by
      rcases le_total a b with hl|hl
      · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hl
        rw [hv]; nlinarith only [Nat.zero_le (v^2)]
      · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hl
        rw [hv]; nlinarith only [Nat.zero_le (v^2)]
    rw [hd] at ham
    have hab : a*b ≤ 27*d^2 := by
      linarith only [ham, Nat.zero_le (d^2)]
    let q := 27*d^2-a*b
    have hq : q+a*b = 27*d^2 := Nat.sub_add_cancel hab
    have hde : M = u^3 + d*q := by
      have hh : a^3+b^3 + 3*a*b*(9*d) = (9*d)^3 := by
        rw [← hd]; ring
      have hp := congrArg (fun t : ℕ => 27*d*t) hq
      linarith only [hh,hp,he,h]
    have hl : 27*d^2 ≤ 4*q := by
      linarith only [ham,hq]
    have hqp : 0 < q := by
      have : 0 < d^2 := by positivity
      omega
    have ht : u^3 < M := by have := Nat.mul_pos hdp hqp; omega
    have hdiff : M-u^3 = d*q := by omega
    refine ⟨u,ht,d,Nat.mem_divisors.mpr ⟨⟨q,hdiff⟩,by omega⟩,?_⟩
    dsimp only
    rw [hdiff,Nat.mul_div_cancel_left _ hdp]
    refine ⟨hl,by omega,?_⟩
    rcases le_total a b with hab'|hba'
    · refine ⟨b-a, ?_⟩
      have hb := Nat.sub_add_cancel hab'
      have hs : (b-a)*(b-a) + 4*a*b = (9*d)^2 := by
        rw [← hd]
        linarith only [congrArg (fun t : ℕ => t^2) hb, congrArg (fun t : ℕ => a*t) hb]
      linarith only [Nat.sub_add_cancel hl,hs,hq]
    · refine ⟨a-b, ?_⟩
      have ha := Nat.sub_add_cancel hba'
      have hs : (a-b)*(a-b) + 4*a*b = (9*d)^2 := by
        rw [← hd]
        linarith only [congrArg (fun t : ℕ => t^2) ha, congrArg (fun t : ℕ => b*t) ha]
      linarith only [Nat.sub_add_cancel hl,hs,hq]
  · rintro ⟨u,hu,d,hd,hl,hq,t,ht⟩
    let q := (M-u^3)/d
    change 4*q-27*d^2 = t*t at ht
    change 27*d^2 ≤ 4*q at hl
    have he : 4*q = 27*d^2 + t^2 := by rw [sq t]; omega
    have hle : t ≤ 9*d := by
      change q ≤ 27*d^2 at hq
      nlinarith only [he,hq]
    have hpar : (9*d-t)%2 = 0 := by
      have hd2 := sq_bit d
      have := sq_bit t
      omega
    let a := (9*d-t)/2
    have ha : 2*a+t = 9*d := by dsimp [a]; omega
    have hm' : M = u^3 + d*q := by
      have : d*q = M-u^3 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      omega
    refine ⟨a,a+t,3*u,?_⟩
    have hsum : 4*(a^3+(a+t)^3) = (9*d)*((9*d)^2 + 3*t^2) := by
      rw [← ha]; ring
    linarith only [hsum, hm', congrArg (fun v : ℕ => 27*d*v) he]

theorem excluded_residue (x y z : ℕ) :
    (x^3+y^3+z^3)%9 ≠ 4 ∧ (x^3+y^3+z^3)%9 ≠ 5 := by
  have aux (n : ℕ) : n^3%9 = 0 ∨ n^3%9 = 1 ∨ n^3%9 = 8 := by
    rw [Nat.pow_mod]
    have hn := Nat.mod_lt n (by decide : 0 < 9)
    generalize n%9 = r at *
    interval_cases r <;> decide
  have h₁ := aux x
  have h₂ := aux y
  have h₃ := aux z
  omega

/-- A forbidden residue after removing powers of 27 rules out that
much simultaneous scaling of all three bases. -/
theorem scale_obstruction {k j r x y z : ℕ} (he : k.factorial = 27^j*r)
    (hr : r%9=4 ∨ r%9=5) (hs : k.factorial = x^3+y^3+z^3) :
    ¬ (3^j ∣ x ∧ 3^j ∣ y ∧ 3^j ∣ z) := by
  rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩
  have hr' : r = a^3+b^3+c^3 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 27^j by positivity)
    rw [← he,hs,show (27 : ℕ)^j = (3^j)^3 by rw [← pow_mul, mul_comm j, pow_mul]; rfl]
    ring
  have := excluded_residue a b c
  omega

/-- The difficult scaling class, including k=88 and 89. At some stage
of dividing out cubes of 3 the residual target is impossible modulo 9. -/
def H1 : Prop :=
  ∀ k : ℕ, 80 < k → (¬ ∃ a : ℕ, k = a^3) →
    (∃ j r : ℕ, k.factorial = 27^j*r ∧ (r%9=4 ∨ r%9=5)) →
    let M := k.factorial / 27
    ∃ u : ℕ, u^3 < M ∧ ∃ d ∈ (M-u^3).divisors,
      let q := (M-u^3)/d
      27*d^2 ≤ 4*q ∧ q ≤ 27*d^2 ∧ IsSquare (4*q-27*d^2)

/-- The class with no such obstruction to scaling by a power of 3. -/
def H2 : Prop :=
  ∀ k : ℕ, 80 < k → (¬ ∃ a : ℕ, k = a^3) →
    (∀ j r : ℕ, k.factorial = 27^j*r → r%9≠4 ∧ r%9≠5) →
    let M := k.factorial / 27
    ∃ u : ℕ, u^3 < M ∧ ∃ d ∈ (M-u^3).divisors,
      let q := (M-u^3)/d
      27*d^2 ≤ 4*q ∧ q ≤ 27*d^2 ∧ IsSquare (4*q-27*d^2)

theorem factorial_test {k : ℕ} (hk : 13 < k) :
    IsTerm k ↔
      let M := k.factorial / 27
      ∃ u : ℕ, u^3 < M ∧ ∃ d ∈ (M-u^3).divisors,
        let q := (M-u^3)/d
        27*d^2 ≤ 4*q ∧ q ≤ 27*d^2 ∧ IsSquare (4*q-27*d^2) := by
  have hd : 243 ∣ k.factorial := dvd_trans (by decide : 243 ∣ Nat.factorial 14)
    (Nat.factorial_dvd_factorial (by omega))
  have hm := Nat.factorial_pos k
  have hM : 0 < k.factorial / 27 := Nat.div_pos
    (by have := Nat.le_of_dvd hm hd; omega) (by decide)
  have hh := square_test hM (by omega)
  rw [Nat.mul_div_cancel' (by omega : 27 ∣ k.factorial)] at hh
  exact hh

theorem necessary (h : type_of% @OMA.S_oeis_a267414.main) : H1 ∧ H2 :=
  ⟨fun k hk _ _ => (factorial_test (by omega : 13 < k)).mp (h k (by omega)),
   fun k hk _ _ => (factorial_test (by omega : 13 < k)).mp (h k (by omega))⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267414.main := by
  intro h₁ h₂ k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k ≤ 80
    · exact verified hk h
    by_cases hc : ∃ a : ℕ, k = a^3
    · obtain ⟨a,ha⟩ := hc
      obtain ⟨x,y,z,he⟩ := ih (k-1) (by omega) (by omega)
      refine ⟨a*x,a*y,a*z,?_⟩
      calc
        k.factorial = k * (k-1).factorial := by
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using Nat.factorial_succ (k-1)
        _ = _ := by rw [he,ha]; ring
    apply (factorial_test hk).mpr
    by_cases hb : ∃ j r : ℕ, k.factorial = 27^j*r ∧ (r%9=4 ∨ r%9=5)
    · exact h₁ k (by omega) hc hb
    · exact h₂ k (by omega) hc (fun j r he =>
        ⟨fun e => hb ⟨j,r,he,Or.inl e⟩, fun e => hb ⟨j,r,he,Or.inr e⟩⟩)

end OMA.R_oeis_a267414_R1
