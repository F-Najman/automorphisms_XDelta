import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Finite.Perm

/-! # Recognising `S₅` (pure group theory)

Let `G` be a group of order `120` such that

* (`hC`) every element of order three has a centralizer of order six, and
* (`hZ`) an involution commuting with an element of order three normalizes no subgroup of
  order five.

Then `G ≅ S₅` (`bring_equiv`).  The proof:

1. `n₅(G) = 6` (a normal Sylow `5` would be normalized, hence centralized, by an element of order
   three).
2. An involution `z` commuting with an element of order three acts without fixed points on the
   six Sylow `5`-subgroups (`hZ`), hence as an odd permutation; the kernel `A` of the sign
   character has order `60`.
3. In `A`: `n₂(A) = 5` (`n₂ ∈ {1, 3}` is excluded since then two distinct Sylow `5`-subgroups
   centralize a Sylow `2`-subgroup; `n₂ = 15` is excluded by Burnside's transfer theorem).
4. `G` acts on the five Sylow `2`-subgroups of `A` by conjugation, faithfully: the kernel contains
   no element of order `5` or `3`, and a normal subgroup of order two would be central,
   contradicting `hZ`.
-/

namespace Paper60.Bring

open Subgroup

section Basic

variable {G : Type*} [Group G]

theorem exists_pow_lt {g x : G} (hg : 0 < orderOf g) (hx : x ∈ zpowers g) :
    ∃ k < orderOf g, g ^ k = x := by
  classical
  have hfin : IsOfFinOrder g := orderOf_pos_iff.mp hg
  rw [hfin.mem_zpowers_iff_mem_range_orderOf] at hx
  obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx
  exact ⟨k, Finset.mem_range.mp hk, hkx⟩

theorem conj_pow_iter {x d : G} {k : ℕ} (h : x * d * x⁻¹ = d ^ k) (n : ℕ) :
    x ^ n * d * (x ^ n)⁻¹ = d ^ (k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc x ^ (n + 1) * d * (x ^ (n + 1))⁻¹ = x * (x ^ n * d * (x ^ n)⁻¹) * x⁻¹ := by
          rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
      _ = x * d ^ (k ^ n) * x⁻¹ := by rw [ih]
      _ = (x * d * x⁻¹) ^ (k ^ n) := by rw [conj_pow]
      _ = d ^ (k ^ (n + 1)) := by rw [h, ← pow_mul, pow_succ, mul_comm (k ^ n) k]

theorem eq_one_of_pow_eq_self {d : G} {m : ℕ} (hd : orderOf d = 3) (h : d = d ^ m)
    (hm : m % 3 = 2 ∨ m % 3 = 0) : False := by
  have h' : d ^ m = d ^ (m % 3) := by rw [← hd, pow_mod_orderOf]
  rcases hm with hm | hm
  · rw [h', hm, sq] at h
    have : d = 1 := by
      have := congrArg (d⁻¹ * ·) h
      simpa using this.symm
    rw [this, orderOf_one] at hd; norm_num at hd
  · rw [h', hm, pow_zero] at h
    rw [h, orderOf_one] at hd; norm_num at hd

/-- An element of order five normalizing a subgroup of order three centralizes it. -/
theorem commute_of_orderOf_five {x d : G} (hd : orderOf d = 3) (hx : orderOf x = 5)
    (h : x * d * x⁻¹ ∈ zpowers d) : x * d = d * x := by
  obtain ⟨k, hk, hkx⟩ := exists_pow_lt (by rw [hd]; norm_num) h
  rw [hd] at hk
  have h5 := conj_pow_iter hkx.symm 5
  have hx5 : x ^ 5 = 1 := hx ▸ pow_orderOf_eq_one x
  rw [hx5, one_mul, inv_one, mul_one] at h5
  interval_cases k
  · exact (eq_one_of_pow_eq_self hd h5 (by norm_num)).elim
  · rw [pow_one] at hkx
    exact mul_inv_eq_iff_eq_mul.mp hkx.symm
  · exact (eq_one_of_pow_eq_self hd h5 (by norm_num)).elim

/-- An element of order three normalizing a subgroup of order five centralizes it. -/
theorem commute_of_orderOf_three {d f : G} (hd : orderOf d = 3) (hf : orderOf f = 5)
    (h : d * f * d⁻¹ ∈ zpowers f) : d * f = f * d := by
  obtain ⟨k, hk, hkx⟩ := exists_pow_lt (by rw [hf]; norm_num) h
  rw [hf] at hk
  have h3 := conj_pow_iter hkx.symm 3
  have hd3 : d ^ 3 = 1 := hd ▸ pow_orderOf_eq_one d
  rw [hd3, one_mul, inv_one, mul_one] at h3
  have hmod : f ^ (k ^ 3) = f ^ (k ^ 3 % 5) := by rw [← hf, pow_mod_orderOf]
  rw [hmod] at h3
  have hf1 : f ≠ 1 := by rintro rfl; rw [orderOf_one] at hf; norm_num at hf
  interval_cases k
  · norm_num at h3; exact (hf1 h3).elim
  · rw [pow_one] at hkx
    exact mul_inv_eq_iff_eq_mul.mp hkx.symm
  all_goals
    norm_num at h3
    exfalso
    have h' : f ^ 1 = f ^ _ := (pow_one f).trans h3
    rw [pow_eq_pow_iff_modEq, hf] at h'
    revert h'; decide

theorem mem_centralizer_singleton {x d : G} (h : x * d = d * x) : x ∈ centralizer {d} := by
  rw [mem_centralizer_iff]
  rintro y rfl
  exact h.symm

/-- Pigeonhole for five iterates. -/
theorem exists_pow_fix {α : Type*} [MulAction G α] {x : G} (hx : orderOf x = 5) (a : α)
    (s : Finset α) (hs : s.card < 5) (hmaps : ∀ i : ℕ, x ^ i • a ∈ s) : x • a = a := by
  classical
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range 5) (t := s) (f := fun i : ℕ ↦ x ^ i • a) (by simpa using hs)
    (fun i _ ↦ hmaps i)
  simp only [Finset.mem_range] at hi hj
  have key : ∀ m, 0 < m → m < 5 → x ^ m • a = a → x • a = a := by
    intro m hm0 hm5 hm
    have hpow : ∀ n : ℕ, (x ^ m) ^ n • a = a := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_smul, hm, ih]
    have h5 : x ^ 5 = 1 := hx ▸ pow_orderOf_eq_one x
    interval_cases m
    · simpa using hm
    · have := hpow 3; rwa [← pow_mul, show 2 * 3 = 5 + 1 by norm_num, pow_add, h5, one_mul,
        pow_one] at this
    · have := hpow 2; rwa [← pow_mul, show 3 * 2 = 5 + 1 by norm_num, pow_add, h5, one_mul,
        pow_one] at this
    · have := hpow 4; rwa [← pow_mul, show 4 * 4 = 5 * 3 + 1 by norm_num, pow_add, pow_mul, h5,
        one_pow, one_mul, pow_one] at this
  have gen : ∀ i j : ℕ, i < j → j < 5 → x ^ i • a = x ^ j • a → x • a = a := by
    intro i j h hj heq
    apply key (j - i) (by omega) (by omega)
    have e : x ^ j • a = x ^ i • x ^ (j - i) • a := by
      rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [← heq] at e
    exact (smul_left_cancel_iff (x ^ i)).mp e.symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact gen i j h hj heq
  · exact gen j i h hi heq.symm

theorem orderOf_dvd_card_of_mem {K : Subgroup G} {x : G} (hx : x ∈ K) :
    orderOf x ∣ Nat.card K := by
  have h := orderOf_dvd_natCard (⟨x, hx⟩ : K)
  rwa [Subgroup.orderOf_mk] at h

end Basic

section SylowHelpers

variable {K : Type*} [Group K] [Finite K]

theorem card_sylow_eq_pow {p a m : ℕ} [hp : Fact p.Prime] (hK : Nat.card K = p ^ a * m)
    (hm : ¬ p ∣ m) (P : Sylow p K) : Nat.card P = p ^ a := by
  rw [P.card_eq_multiplicity, hK]
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) hm0, Finsupp.add_apply,
    hp.out.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

theorem card_sylow_dvd {p a m : ℕ} [hp : Fact p.Prime] (hK : Nat.card K = p ^ a * m)
    (hm : ¬ p ∣ m) : Nat.card (Sylow p K) ∣ m ∧ Nat.card (Sylow p K) ≡ 1 [MOD p] := by
  obtain ⟨P⟩ : Nonempty (Sylow p K) := inferInstance
  have h1 := P.card_dvd_index
  have h2 := (P : Subgroup K).card_mul_index
  rw [card_sylow_eq_pow hK hm P, hK] at h2
  have : (P : Subgroup K).index = m :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos a) h2
  exact ⟨this ▸ h1, card_sylow_modEq_one p K⟩

theorem exists_generator {p : ℕ} [hp : Fact p.Prime] (P : Subgroup K) (hP : Nat.card P = p) :
    ∃ x : K, orderOf x = p ∧ zpowers x = P := by
  have hnt : P ≠ ⊥ := by
    intro h; rw [h, Subgroup.card_bot] at hP; exact hp.out.one_lt.ne hP
  obtain ⟨x, hx1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp hnt)
  have hxP' : (x : K) ∈ P := x.2
  have hdvd := orderOf_dvd_card_of_mem hxP'
  rw [hP] at hdvd
  have hord : orderOf (x : K) = p := by
    rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h | h
    · exfalso; apply hx1; ext; simpa using orderOf_eq_one_iff.mp h
    · exact h
  refine ⟨x, hord, ?_⟩
  apply Subgroup.eq_of_le_of_card_ge ((zpowers_le (H := P)).mpr hxP')
  rw [hP, Nat.card_zpowers, hord]

theorem exists_sylow_eq_zpowers {p a m : ℕ} [hp : Fact p.Prime] (hK : Nat.card K = p ^ a * m)
    (hm : ¬ p ∣ m) {x : K} (hx : orderOf x = p ^ a) :
    ∃ P : Sylow p K, (P : Subgroup K) = zpowers x := by
  have hpg : IsPGroup p (zpowers x) :=
    IsPGroup.iff_card.mpr ⟨a, by rw [Nat.card_zpowers, hx]⟩
  obtain ⟨P, hP⟩ := hpg.exists_le_sylow
  refine ⟨P, (Subgroup.eq_of_le_of_card_ge hP ?_).symm⟩
  rw [card_sylow_eq_pow hK hm P, Nat.card_zpowers, hx]

theorem zpowers_eq_of_card_sylow_eq_one {p m : ℕ} [hp : Fact p.Prime] (hK : Nat.card K = p * m)
    (hm : ¬ p ∣ m) (h1 : Nat.card (Sylow p K) = 1) {x y : K} (hx : orderOf x = p)
    (hy : orderOf y = p) : zpowers x = zpowers y := by
  have hK' : Nat.card K = p ^ 1 * m := by rw [pow_one, hK]
  obtain ⟨P, hP⟩ := exists_sylow_eq_zpowers hK' hm (x := x) (by rw [hx, pow_one])
  obtain ⟨Q, hQ⟩ := exists_sylow_eq_zpowers hK' hm (x := y) (by rw [hy, pow_one])
  have : Subsingleton (Sylow p K) := Finite.card_le_one_iff_subsingleton.mp h1.le
  rw [← hP, ← hQ, Subsingleton.elim P Q]

end SylowHelpers

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

open scoped Pointwise in
theorem conj_mem_of_smul_eq {G : Type*} [Group G] {p : ℕ} {P : Sylow p G} {z : G}
    (h : z • P = P) {q : G} (hq : q ∈ (P : Subgroup G)) : z * q * z⁻¹ ∈ (P : Subgroup G) := by
  have := Subgroup.smul_mem_pointwise_smul q (MulAut.conj z) (P : Subgroup G) hq
  rw [← Sylow.coe_subgroup_smul, h] at this
  simpa [MulAut.smul_def] using this

set_option linter.unusedSectionVars false

section Sixty

variable {H : Type*} [Group H] [Finite H] (h60 : Nat.card H = 60)
  (hC : ∀ d : H, orderOf d = 3 → Nat.card (centralizer ({d} : Set H)) ∣ 6)
include h60 hC

theorem sixty_exists_three : ∃ d : H, orderOf d = 3 :=
  exists_prime_orderOf_dvd_card' 3 (by rw [h60]; norm_num)

omit hC in
theorem sixty_exists_five : ∃ f : H, orderOf f = 5 :=
  exists_prime_orderOf_dvd_card' 5 (by rw [h60]; norm_num)

/-- No element of order five centralizes an element of order three. -/
theorem sixty_not_commute {d f : H} (hd : orderOf d = 3) (hf : orderOf f = 5)
    (h : d * f = f * d) : False := by
  have hfC : f ∈ centralizer ({d} : Set H) := mem_centralizer_singleton h.symm
  have h1 := (orderOf_dvd_card_of_mem hfC).trans (hC d hd)
  rw [hf] at h1
  norm_num at h1

theorem sixty_card_sylow_five : Nat.card (Sylow 5 H) = 6 := by
  have hK : Nat.card H = 5 ^ 1 * 12 := by rw [h60]; norm_num
  obtain ⟨hdvd, hmod⟩ := card_sylow_dvd hK (by norm_num)
  have hle : Nat.card (Sylow 5 H) ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < Nat.card (Sylow 5 H) := Nat.card_pos
  have hcases : Nat.card (Sylow 5 H) = 1 ∨ Nat.card (Sylow 5 H) = 6 := by
    unfold Nat.ModEq at hmod
    interval_cases h : Nat.card (Sylow 5 H) <;> simp_all
  rcases hcases with h1 | h6
  · exfalso
    obtain ⟨d, hd⟩ := sixty_exists_three h60 hC
    obtain ⟨f, hf⟩ := sixty_exists_five h60
    obtain ⟨P, hP⟩ := exists_sylow_eq_zpowers hK (by norm_num) (x := f) (by rw [hf]; norm_num)
    have : Subsingleton (Sylow 5 H) := Finite.card_le_one_iff_subsingleton.mp h1.le
    have hN := P.normal_of_subsingleton
    have hmem : d * f * d⁻¹ ∈ zpowers f := by
      rw [← hP]; exact hN.conj_mem f (hP ▸ mem_zpowers f) d
    exact sixty_not_commute h60 hC hd hf (commute_of_orderOf_three hd hf hmem)
  · exact h6

omit hC in
theorem centralizes_of_normalizes {Q : Subgroup H} (hQ : Nat.card Q = 4) {x : H}
    (hx : orderOf x = 5) (hN : ∀ q ∈ Q, x * q * x⁻¹ ∈ Q) : ∀ q ∈ Q, x * q = q * x := by
  classical
  have := Fintype.ofFinite H
  intro q hq
  by_cases hq1 : q = 1
  · rw [hq1, mul_one, one_mul]
  let s : Finset H := (Finset.univ.filter (· ∈ Q)).erase 1
  have hs : s.card < 5 := by
    have h4 : (Finset.univ.filter (· ∈ Q)).card = 4 := by
      rw [← hQ, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := Finset.card_erase_le (s := Finset.univ.filter (· ∈ Q)) (a := (1 : H))
    have h1 : (1 : H) ∈ Finset.univ.filter (· ∈ Q) := by simp [Q.one_mem]
    rw [Finset.card_erase_of_mem h1, h4]
    norm_num
  have hxc : orderOf (ConjAct.toConjAct x) = 5 := by
    rw [← hx]
    exact orderOf_injective ConjAct.toConjAct.toMonoidHom ConjAct.toConjAct.injective x
  have hiter : ∀ i : ℕ, ConjAct.toConjAct x ^ i • q ∈ Q := by
    intro i
    induction i with
    | zero => simpa using hq
    | succ i ih =>
      rw [pow_succ', mul_smul, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
      exact hN _ ih
  have hfix := exists_pow_fix hxc q s hs fun i ↦ by
    refine Finset.mem_erase.mpr ⟨?_, by simpa using hiter i⟩
    intro h1
    have : q = 1 := by
      have := congrArg (fun y ↦ (ConjAct.toConjAct x ^ i)⁻¹ • y) h1
      simpa using this
    exact hq1 this
  rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at hfix
  exact mul_inv_eq_iff_eq_mul.mp hfix

theorem not_three_dvd_centralizer {Q : Subgroup H} (hQ : Nat.card Q = 4) :
    ¬ 3 ∣ Nat.card (centralizer (Q : Set H)) := by
  intro h3
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 3 h3
  have hy' : orderOf (y : H) = 3 := by rw [Subgroup.orderOf_coe, hy]
  have hle : Q ≤ centralizer ({(y : H)} : Set H) := by
    intro q hq
    rw [mem_centralizer_iff]
    rintro _ rfl
    exact ((mem_centralizer_iff.mp y.2) q hq).symm
  have := (card_dvd_of_le hle).trans (hC _ hy')
  rw [hQ] at this
  norm_num at this

theorem zpowers_eq_of_not_three_dvd (L : Subgroup H) (hL : ¬ 3 ∣ Nat.card L) {x y : H}
    (hxL : x ∈ L) (hyL : y ∈ L) (hx : orderOf x = 5) (hy : orderOf y = 5) :
    zpowers x = zpowers y := by
  have h5 : 5 ∣ Nat.card L := hx ▸ orderOf_dvd_card_of_mem hxL
  obtain ⟨m, hm⟩ := h5
  have hLd : Nat.card L ∣ 60 := h60 ▸ Subgroup.card_subgroup_dvd_card L
  have hm4 : m ∣ 4 := by
    have hcop : Nat.Coprime (Nat.card L) 3 :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hL))
    have h20 : Nat.card L ∣ 20 := hcop.dvd_of_dvd_mul_left (by simpa using hLd)
    rw [hm] at h20
    exact Nat.dvd_of_mul_dvd_mul_left (k := 5) (by norm_num) (h20 : 5 * m ∣ 5 * 4)
  have hm5 : ¬ 5 ∣ m := fun h ↦ by
    have := Nat.le_of_dvd (by norm_num) (h.trans hm4); omega
  obtain ⟨hdvd, hmod⟩ := card_sylow_dvd (K := L) (a := 1) (by rw [hm, pow_one]) hm5
  have h1 : Nat.card (Sylow 5 L) = 1 := by
    have hle := Nat.le_of_dvd (by norm_num) (hdvd.trans hm4)
    have hpos : 0 < Nat.card (Sylow 5 L) := Nat.card_pos
    unfold Nat.ModEq at hmod
    interval_cases h : Nat.card (Sylow 5 L) <;> simp_all
  have key := zpowers_eq_of_card_sylow_eq_one (K := L) hm hm5 h1
    (x := ⟨x, hxL⟩) (y := ⟨y, hyL⟩) (by rw [Subgroup.orderOf_mk, hx])
    (by rw [Subgroup.orderOf_mk, hy])
  have := congrArg (Subgroup.map L.subtype) key
  simpa [MonoidHom.map_zpowers] using this

/-- Two elements of order five normalizing a subgroup of order four generate the same
subgroup. -/
theorem zpowers_eq_of_normalize {Q : Subgroup H} (hQ : Nat.card Q = 4) {x y : H}
    (hx : orderOf x = 5) (hy : orderOf y = 5) (hxN : ∀ q ∈ Q, x * q * x⁻¹ ∈ Q)
    (hyN : ∀ q ∈ Q, y * q * y⁻¹ ∈ Q) : zpowers x = zpowers y := by
  have cx := centralizes_of_normalizes h60 hQ hx hxN
  have cy := centralizes_of_normalizes h60 hQ hy hyN
  refine zpowers_eq_of_not_three_dvd h60 hC _ (not_three_dvd_centralizer h60 hC hQ)
    ?_ ?_ hx hy
  · rw [mem_centralizer_iff]; intro q hq; exact (cx q hq).symm
  · rw [mem_centralizer_iff]; intro q hq; exact (cy q hq).symm

theorem exists_two_fives : ∃ x y : H, orderOf x = 5 ∧ orderOf y = 5 ∧ zpowers x ≠ zpowers y := by
  have h6 := sixty_card_sylow_five h60 hC
  have : Nontrivial (Sylow 5 H) := Finite.one_lt_card_iff_nontrivial.mp (by rw [h6]; norm_num)
  obtain ⟨P, Q, hPQ⟩ := exists_pair_ne (Sylow 5 H)
  have hK : Nat.card H = 5 ^ 1 * 12 := by rw [h60]; norm_num
  obtain ⟨x, hx, hxP⟩ := exists_generator (P : Subgroup H) (by
    rw [card_sylow_eq_pow hK (by norm_num) P, pow_one])
  obtain ⟨y, hy, hyQ⟩ := exists_generator (Q : Subgroup H) (by
    rw [card_sylow_eq_pow hK (by norm_num) Q, pow_one])
  refine ⟨x, y, hx, hy, fun h ↦ hPQ ?_⟩
  exact Sylow.ext (hxP.symm.trans (h.trans hyQ))

theorem sixty_card_sylow_two : Nat.card (Sylow 2 H) = 5 := by
  have hK : Nat.card H = 2 ^ 2 * 15 := by rw [h60]; norm_num
  obtain ⟨hdvd, hmod⟩ := card_sylow_dvd hK (by norm_num)
  have hle : Nat.card (Sylow 2 H) ≤ 15 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < Nat.card (Sylow 2 H) := Nat.card_pos
  have hcases : Nat.card (Sylow 2 H) ≤ 3 ∨ Nat.card (Sylow 2 H) = 5 ∨
      Nat.card (Sylow 2 H) = 15 := by
    interval_cases h : Nat.card (Sylow 2 H) <;> simp_all
  rcases hcases with h3 | h5 | h15
  · exfalso
    classical
    have := Fintype.ofFinite (Sylow 2 H)
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_two_fives h60 hC
    obtain ⟨Q⟩ : Nonempty (Sylow 2 H) := inferInstance
    have hQ : Nat.card Q = 4 := card_sylow_eq_pow hK (by norm_num) Q
    have hnorm : ∀ z : H, orderOf z = 5 → ∀ q ∈ (Q : Subgroup H), z * q * z⁻¹ ∈ (Q : Subgroup H) := by
      intro z hz
      have hfix := exists_pow_fix hz Q Finset.univ (by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega) (fun _ ↦ Finset.mem_univ _)
      intro q hq
      exact conj_mem_of_smul_eq hfix hq
    exact hxy (zpowers_eq_of_normalize h60 hC hQ hx hy (hnorm x hx) (hnorm y hy))
  · exact h5
  · exfalso
    obtain ⟨Q⟩ : Nonempty (Sylow 2 H) := inferInstance
    have hQ : Nat.card Q = 4 := card_sylow_eq_pow hK (by norm_num) Q
    have hidx := Q.card_eq_index_normalizer
    rw [h15] at hidx
    have hNcard : Nat.card (normalizer (Q : Set H)) = 4 := by
      have := (normalizer (Q : Set H)).card_mul_index
      rw [← hidx, h60] at this
      omega
    have hle : (Q : Subgroup H) ≤ normalizer (Q : Set H) := by
      intro x hx; rw [← Sylow.coe_coe]; exact le_normalizer hx
    have hNQ : normalizer (Q : Set H) = (Q : Subgroup H) :=
      (Subgroup.eq_of_le_of_card_ge hle (by rw [hNcard, hQ])).symm
    have hcomm : ∀ a b : (Q : Subgroup H), a * b = b * a := by
      have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := Q)
        (by rw [hQ]; norm_num)
      exact fun a b ↦ this.is_comm.comm a b
    have hP : normalizer (Q : Set H) ≤ centralizer (Q : Set H) := by
      intro n hn
      rw [hNQ] at hn
      rw [mem_centralizer_iff]
      intro q hq
      exact congrArg Subtype.val (hcomm ⟨q, hq⟩ ⟨n, hn⟩)
    set φ := MonoidHom.transferSylow Q hP
    have hcompl := MonoidHom.ker_transferSylow_isComplement' Q hP
    have hMcard : Nat.card φ.ker = 15 := by
      have := hcompl.card_mul_card
      rw [hQ, h60] at this
      exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4) (this.trans (by norm_num))
    have hmem : ∀ z : H, orderOf z = 3 ∨ orderOf z = 5 → z ∈ φ.ker := by
      intro z hz
      rw [MonoidHom.mem_ker]
      have h4 : orderOf (φ z) ∣ 4 := hQ ▸ orderOf_dvd_natCard (φ z)
      have hz' : orderOf (φ z) ∣ orderOf z := orderOf_map_dvd φ z
      rw [← orderOf_eq_one_iff]
      rcases hz with hz | hz <;> rw [hz] at hz'
      · have := Nat.dvd_gcd hz' h4
        exact Nat.dvd_one.mp (by simpa using this)
      · have := Nat.dvd_gcd hz' h4
        exact Nat.dvd_one.mp (by simpa using this)
    obtain ⟨d, hd⟩ := sixty_exists_three h60 hC
    obtain ⟨f, hf⟩ := sixty_exists_five h60
    have hdM := hmem d (Or.inl hd)
    have hfM := hmem f (Or.inr hf)
    have hM : Nat.card φ.ker = 5 ^ 1 * 3 := by rw [hMcard]; norm_num
    obtain ⟨hdvd5, hmod5⟩ := card_sylow_dvd hM (by norm_num)
    have h1 : Nat.card (Sylow 5 φ.ker) = 1 := by
      have hle := Nat.le_of_dvd (by norm_num) hdvd5
      have hpos : 0 < Nat.card (Sylow 5 φ.ker) := Nat.card_pos
      unfold Nat.ModEq at hmod5
      interval_cases h : Nat.card (Sylow 5 φ.ker) <;> simp_all
    obtain ⟨P, hP⟩ := exists_sylow_eq_zpowers hM (by norm_num) (x := (⟨f, hfM⟩ : φ.ker))
      (by rw [Subgroup.orderOf_mk, hf, pow_one])
    have : Subsingleton (Sylow 5 φ.ker) := Finite.card_le_one_iff_subsingleton.mp h1.le
    have hN := P.normal_of_subsingleton
    have hconj := hN.conj_mem _ (hP ▸ mem_zpowers _) (⟨d, hdM⟩ : φ.ker)
    rw [hP] at hconj
    have hconj' := congrArg (fun s ↦ (⟨d, hdM⟩ : φ.ker) * ⟨f, hfM⟩ * (⟨d, hdM⟩ : φ.ker)⁻¹ ∈ s)
      (rfl : zpowers (⟨f, hfM⟩ : φ.ker) = _)
    have hmemH : d * f * d⁻¹ ∈ zpowers f := by
      have := Subgroup.mem_map_of_mem φ.ker.subtype hconj
      simpa [MonoidHom.map_zpowers] using this
    exact sixty_not_commute h60 hC hd hf (commute_of_orderOf_three hd hf hmemH)

theorem sixty_card_sylow_three : Nat.card (Sylow 3 H) = 10 := by
  have hK : Nat.card H = 3 ^ 1 * 20 := by rw [h60]; norm_num
  obtain ⟨hdvd, hmod⟩ := card_sylow_dvd hK (by norm_num)
  have hle : Nat.card (Sylow 3 H) ≤ 20 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < Nat.card (Sylow 3 H) := Nat.card_pos
  have hcases : Nat.card (Sylow 3 H) = 1 ∨ Nat.card (Sylow 3 H) = 4 ∨
      Nat.card (Sylow 3 H) = 10 := by
    unfold Nat.ModEq at hmod
    interval_cases h : Nat.card (Sylow 3 H) <;> simp_all
  obtain ⟨d, hd⟩ := sixty_exists_three h60 hC
  obtain ⟨D, hD⟩ := exists_sylow_eq_zpowers hK (by norm_num) (x := d) (by rw [hd, pow_one])
  have key : ¬ 5 ∣ Nat.card (normalizer (D : Set H)) := by
    intro h5
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 5 h5
    have hx' : orderOf (x : H) = 5 := by rw [Subgroup.orderOf_coe, hx]
    have hfix : (x : H) • D = D := Sylow.smul_eq_iff_mem_normalizer.mpr x.2
    have hmem : (x : H) * d * (x : H)⁻¹ ∈ zpowers d := by
      rw [← hD]; exact conj_mem_of_smul_eq hfix (hD ▸ mem_zpowers d)
    exact sixty_not_commute h60 hC hd hx' (commute_of_orderOf_five hd hx' hmem).symm
  have hidx := D.card_eq_index_normalizer
  have hmul := (normalizer (D : Set H)).card_mul_index
  rw [← hidx, h60] at hmul
  rcases hcases with h | h | h
  · rw [h] at hmul; exact (key ⟨12, by omega⟩).elim
  · rw [h] at hmul; exact (key ⟨3, by omega⟩).elim
  · exact h

/-- Not every element of order three normalizes a given Sylow `2`-subgroup. -/
theorem sixty_exists_not_normalize (Q : Sylow 2 H) : ∃ x : H, orderOf x = 3 ∧ x • Q ≠ Q := by
  classical
  by_contra hcon
  push_neg at hcon
  have := Fintype.ofFinite H
  have := Fintype.ofFinite (Sylow 3 H)
  have hK2 : Nat.card H = 2 ^ 2 * 15 := by rw [h60]; norm_num
  have hK3 : Nat.card H = 3 ^ 1 * 20 := by rw [h60]; norm_num
  have hQ : Nat.card Q = 4 := card_sylow_eq_pow hK2 (by norm_num) Q
  have hN : Nat.card (normalizer (Q : Set H)) = 12 := by
    have hidx := Q.card_eq_index_normalizer
    rw [sixty_card_sylow_two h60 hC] at hidx
    have := (normalizer (Q : Set H)).card_mul_index
    rw [← hidx, h60] at this
    omega
  have hgen : ∀ P : Sylow 3 H, ∃ x : H, orderOf x = 3 ∧ zpowers x = P := fun P ↦
    exists_generator (P : Subgroup H) (by rw [card_sylow_eq_pow hK3 (by norm_num) P, pow_one])
  choose g hg using hgen
  let A3 := Finset.univ.filter (fun x : H ↦ orderOf x = 3)
  let QF := Finset.univ.filter (fun x : H ↦ x ∈ (Q : Subgroup H))
  let NF := Finset.univ.filter (fun x : H ↦ x ∈ normalizer (Q : Set H))
  have hA3 : 10 ≤ A3.card := by
    have := Finset.card_le_card_of_injOn g (s := Finset.univ) (t := A3)
      (by intro P _; simp [A3, (hg P).1])
      (by
        intro P _ P' _ h
        exact Sylow.ext ((hg P).2.symm.trans ((congrArg zpowers h).trans (hg P').2)))
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, sixty_card_sylow_three h60 hC] at this
  have hQF : QF.card = 4 := by rw [← hQ, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hNF : NF.card = 12 := by rw [← hN, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : Disjoint A3 QF := by
    rw [Finset.disjoint_left]
    intro x hx hxQ
    simp only [A3, QF, Finset.mem_filter, Finset.mem_univ, true_and] at hx hxQ
    have := orderOf_dvd_card_of_mem hxQ
    rw [hQ, hx] at this; norm_num at this
  have hsub : A3 ∪ QF ⊆ NF := by
    intro x hx
    simp only [A3, QF, NF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx ⊢
    rcases hx with hx | hx
    · exact Sylow.smul_eq_iff_mem_normalizer.mp (hcon x hx)
    · rw [← Sylow.coe_coe]; exact le_normalizer hx
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hNF, hQF] at this
  omega

/-- A normal `2`-subgroup has order at most two. -/
theorem sixty_card_normal_two (L : Subgroup H) [L.Normal] (hL : IsPGroup 2 L) :
    Nat.card L ∣ 2 := by
  have hK2 : Nat.card H = 2 ^ 2 * 15 := by rw [h60]; norm_num
  have hle : ∀ Q : Sylow 2 H, L ≤ Q := fun Q ↦ hL.le_sylow_of_normal Q
  obtain ⟨Q⟩ : Nonempty (Sylow 2 H) := inferInstance
  have hQ : Nat.card Q = 4 := card_sylow_eq_pow hK2 (by norm_num) Q
  have h4 : Nat.card L ∣ 4 := hQ ▸ card_dvd_of_le (hle Q)
  have hne : Nat.card L ≠ 4 := by
    intro h4'
    have heq : ∀ Q' : Sylow 2 H, (Q' : Subgroup H) = L := fun Q' ↦
      (Subgroup.eq_of_le_of_card_ge (hle Q')
        (by rw [h4', card_sylow_eq_pow hK2 (by norm_num) Q']; norm_num)).symm
    have : Subsingleton (Sylow 2 H) := ⟨fun A B ↦ Sylow.ext ((heq A).trans (heq B).symm)⟩
    have := Finite.card_le_one_iff_subsingleton.mpr this
    rw [sixty_card_sylow_two h60 hC] at this
    norm_num at this
  have hle4 : Nat.card L ≤ 4 := Nat.le_of_dvd (by norm_num) h4
  interval_cases h : Nat.card L <;> simp_all

end Sixty

section Conj

variable {G : Type*} [Group G]

/-- Conjugation on a normal subgroup. -/
def conjOn (A : Subgroup G) [hA : A.Normal] : G →* MulAut A where
  toFun g :=
    { toFun := fun x ↦ ⟨g * x * g⁻¹, hA.conj_mem x x.2 g⟩
      invFun := fun x ↦ ⟨g⁻¹ * x * g⁻¹⁻¹, hA.conj_mem x x.2 g⁻¹⟩
      left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
      map_mul' := fun x y ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  map_one' := MulEquiv.ext fun x ↦ Subtype.ext (by simp)
  map_mul' g h := MulEquiv.ext fun x ↦ Subtype.ext (by simp [mul_assoc])

theorem conjOn_coe (A : Subgroup G) [A.Normal] (h : A) : conjOn A (h : G) = MulAut.conj h :=
  MulEquiv.ext fun _ ↦ Subtype.ext rfl

end Conj

section OneTwenty

variable {G : Type*} [Group G] [Finite G]

/-- The sign of the conjugation action on the Sylow `5`-subgroups. -/
noncomputable def signHom (G : Type*) [Group G] [Finite G] : G →* ℤˣ :=
  letI := Fintype.ofFinite (Sylow 5 G)
  letI := Classical.decEq (Sylow 5 G)
  Equiv.Perm.sign.comp (MulAction.toPermHom G (Sylow 5 G))

/-- `G` acting on the Sylow `2`-subgroups of `ker (signHom G)`. -/
noncomputable def psi (G : Type*) [Group G] [Finite G] :
    G →* Equiv.Perm (Sylow 2 (signHom G).ker) :=
  (MulAction.toPermHom (MulAut (signHom G).ker) (Sylow 2 (signHom G).ker)).comp
    (conjOn (signHom G).ker)

theorem psi_coe (h : (signHom G).ker) (Q : Sylow 2 (signHom G).ker) :
    psi G (h : G) Q = h • Q := by
  change conjOn (signHom G).ker (h : G) • Q = h • Q
  rw [conjOn_coe, Sylow.smul_def]

variable (h120 : Nat.card G = 120)
  (hC : ∀ d : G, orderOf d = 3 → Nat.card (centralizer ({d} : Set G)) = 6)
  (hZ : ∀ z d f : G, orderOf z = 2 → orderOf d = 3 → orderOf f = 5 → z * d = d * z →
    z * f * z⁻¹ ∉ zpowers f)
include h120 hC hZ

theorem g_exists_three : ∃ d : G, orderOf d = 3 :=
  exists_prime_orderOf_dvd_card' 3 (by rw [h120]; norm_num)

theorem g_exists_five : ∃ f : G, orderOf f = 5 :=
  exists_prime_orderOf_dvd_card' 5 (by rw [h120]; norm_num)

theorem g_exists_comm_inv : ∃ z d : G, orderOf z = 2 ∧ orderOf d = 3 ∧ z * d = d * z := by
  obtain ⟨d, hd⟩ := g_exists_three h120 hC hZ
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({d} : Set G)) 2
    (by rw [hC d hd]; norm_num)
  refine ⟨z, d, by rw [Subgroup.orderOf_coe, hz], hd, ?_⟩
  exact ((mem_centralizer_iff.mp z.2) d rfl).symm

theorem g_no_central_involution {k : G} (hk : orderOf k = 2) (hc : ∀ g : G, g * k = k * g) :
    False := by
  obtain ⟨d, hd⟩ := g_exists_three h120 hC hZ
  obtain ⟨f, hf⟩ := g_exists_five h120 hC hZ
  apply hZ k d f hk hd hf (hc d).symm
  rw [← hc f, mul_inv_cancel_right]
  exact mem_zpowers f

theorem g_normal_card_two (M : Subgroup G) [hM : M.Normal] (h2 : Nat.card M = 2) : False := by
  classical
  have hne : M ≠ ⊥ := by
    intro h; rw [h, Subgroup.card_bot] at h2; norm_num at h2
  obtain ⟨k, hk1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hkM : (k : G) ∈ M := k.2
  have hk1' : (k : G) ≠ 1 := fun h ↦ hk1 (Subtype.ext h)
  have hord : orderOf (k : G) = 2 := by
    have := orderOf_dvd_card_of_mem hkM
    rw [h2] at this
    rcases (Nat.dvd_prime Nat.prime_two).mp this with h | h
    · exact (hk1' (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hmem : ∀ x ∈ M, x = 1 ∨ x = (k : G) := by
    intro x hx
    by_contra hcon
    push_neg at hcon
    have := Fintype.ofFinite M
    have h3 : ({1, k, ⟨x, hx⟩} : Finset M).card = 3 := by
      refine Finset.card_eq_three.mpr ⟨1, k, ⟨x, hx⟩, fun h ↦ hk1 h.symm, ?_, ?_, rfl⟩
      · intro h; exact hcon.1 (congrArg Subtype.val h).symm
      · intro h; exact hcon.2 (congrArg Subtype.val h).symm
    have := Finset.card_le_univ ({1, k, ⟨x, hx⟩} : Finset M)
    rw [h3, ← Nat.card_eq_fintype_card, h2] at this
    omega
  apply g_no_central_involution h120 hC hZ hord
  intro g
  have hc := hM.conj_mem _ hkM g
  rcases hmem _ hc with h | h
  · exfalso; apply hk1'
    have := congrArg (fun y ↦ g⁻¹ * y * g) h
    simpa [mul_assoc] using this
  · exact mul_inv_eq_iff_eq_mul.mp h

theorem g_card_sylow_five : Nat.card (Sylow 5 G) = 6 := by
  have hK : Nat.card G = 5 ^ 1 * 24 := by rw [h120]; norm_num
  obtain ⟨hdvd, hmod⟩ := card_sylow_dvd hK (by norm_num)
  have hle : Nat.card (Sylow 5 G) ≤ 24 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
  have hcases : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by
    unfold Nat.ModEq at hmod
    interval_cases h : Nat.card (Sylow 5 G) <;> simp_all
  rcases hcases with h1 | h6
  · exfalso
    obtain ⟨d, hd⟩ := g_exists_three h120 hC hZ
    obtain ⟨f, hf⟩ := g_exists_five h120 hC hZ
    obtain ⟨P, hP⟩ := exists_sylow_eq_zpowers hK (by norm_num) (x := f) (by rw [hf]; norm_num)
    have : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    have hN := P.normal_of_subsingleton
    have hmem : d * f * d⁻¹ ∈ zpowers f := by
      rw [← hP]; exact hN.conj_mem f (hP ▸ mem_zpowers f) d
    have hcomm := commute_of_orderOf_three hd hf hmem
    have hfC : f ∈ centralizer ({d} : Set G) := mem_centralizer_singleton hcomm.symm
    have := orderOf_dvd_card_of_mem hfC
    rw [hC d hd, hf] at this
    norm_num at this
  · exact h6

theorem g_exists_generator (P : Sylow 5 G) : ∃ f : G, orderOf f = 5 ∧ zpowers f = P := by
  have hK : Nat.card G = 5 ^ 1 * 24 := by rw [h120]; norm_num
  exact exists_generator (P : Subgroup G) (by rw [card_sylow_eq_pow hK (by norm_num) P, pow_one])

theorem g_sign_z {z d : G} (hz : orderOf z = 2) (hd : orderOf d = 3) (hzd : z * d = d * z) :
    signHom G z = -1 := by
  unfold signHom
  letI := Fintype.ofFinite (Sylow 5 G)
  letI := Classical.decEq (Sylow 5 G)
  rw [MonoidHom.comp_apply]
  set σ := MulAction.toPermHom G (Sylow 5 G) z with hσ
  have hfree : ∀ P : Sylow 5 G, σ P ≠ P := by
    intro P hP
    have hP' : z • P = P := hP
    obtain ⟨f, hf, hfP⟩ := g_exists_generator h120 hC hZ P
    apply hZ z d f hz hd hf hzd
    rw [hfP]
    exact conj_mem_of_smul_eq hP' (hfP ▸ mem_zpowers f)
  have hσ2 : σ ^ 2 = 1 := by
    rw [hσ, ← map_pow, ← hz, pow_orderOf_eq_one, map_one]
  have hσ1 : σ ≠ 1 := by
    intro h
    obtain ⟨P⟩ : Nonempty (Sylow 5 G) := inferInstance
    exact hfree P (by rw [h]; rfl)
  have hord : orderOf σ = 2 := orderOf_eq_prime hσ2 hσ1
  obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (σ := σ) (by rw [hord]; exact Nat.prime_two)
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall fun P ↦ Equiv.Perm.mem_support.mpr (hfree P)
  have hsum := Equiv.Perm.sum_cycleType σ
  rw [hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card, g_card_sylow_five h120 hC hZ, hn,
    hord, Multiset.sum_replicate, smul_eq_mul] at hsum
  have hn2 : n = 2 := by omega
  rw [Equiv.Perm.sign_of_cycleType, hn, hord, hn2, Multiset.sum_replicate,
    Multiset.card_replicate]
  decide

theorem g_card_A : Nat.card (signHom G).ker = 60 := by
  obtain ⟨z, d, hz, hd, hzd⟩ := g_exists_comm_inv h120 hC hZ
  have hs := g_sign_z h120 hC hZ hz hd hzd
  have hrange : (signHom G).range = ⊤ := by
    rw [eq_top_iff]
    intro u _
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_mem _
    · exact ⟨z, hs⟩
  have hidx : (signHom G).ker.index = 2 := by
    rw [Subgroup.index_ker, hrange, Subgroup.card_top, Nat.card_eq_fintype_card]
    rfl
  have := (signHom G).ker.card_mul_index
  rw [hidx, h120] at this
  omega

omit hC hZ h120 in
theorem g_mem_A_of_odd {g : G} (hg : Odd (orderOf g)) : g ∈ (signHom G).ker := by
  rw [MonoidHom.mem_ker]
  have h1 : signHom G g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rcases Int.units_eq_one_or (signHom G g) with h | h
  · exact h
  · rw [h, hg.neg_one_pow] at h1; exact absurd h1 (by decide)

theorem g_hC_A (d : (signHom G).ker) (hd : orderOf d = 3) :
    Nat.card (centralizer ({d} : Set (signHom G).ker)) ∣ 6 := by
  have hd' : orderOf (d : G) = 3 := by rw [Subgroup.orderOf_coe, hd]
  rw [← hC _ hd']
  have hle : (centralizer ({d} : Set (signHom G).ker)).map (signHom G).ker.subtype ≤
      centralizer ({(d : G)} : Set G) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_centralizer_iff] at hx
    rw [mem_centralizer_iff]
    rintro _ rfl
    exact congrArg Subtype.val (hx d rfl)
  have := card_dvd_of_le hle
  rwa [Subgroup.card_map_of_injective (Subgroup.subtype_injective _)] at this

omit h120 hC hZ in
open scoped Pointwise in
theorem conj_mem_smul {p : ℕ} {P : Sylow p G} (c : G) {g : G} (hg : g ∈ (P : Subgroup G)) :
    c * g * c⁻¹ ∈ ((c • P : Sylow p G) : Subgroup G) := by
  rw [Sylow.coe_subgroup_smul]
  have := Subgroup.smul_mem_pointwise_smul g (MulAut.conj c) (P : Subgroup G) hg
  simpa [MulAut.smul_def] using this

omit hC hZ h120 in
theorem orderOf_conj' (c g : G) : orderOf (c * g * c⁻¹) = orderOf g :=
  orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective g

theorem psi_fix {g : G} (hg : g ∈ (psi G).ker) (x : (signHom G).ker) (hx : (x : G) = g)
    (Q : Sylow 2 (signHom G).ker) : x • Q = Q := by
  rw [← psi_coe, hx, MonoidHom.mem_ker.mp hg]
  rfl

theorem g_ker_no_five {g : G} (hg : g ∈ (psi G).ker) (hg5 : orderOf g = 5) : False := by
  have h60 := g_card_A h120 hC hZ
  have hCA := g_hC_A h120 hC hZ
  have hK : Nat.card G = 5 ^ 1 * 24 := by rw [h120]; norm_num
  obtain ⟨P, hP⟩ := exists_sylow_eq_zpowers hK (by norm_num) (x := g) (by rw [hg5, pow_one])
  have : Nontrivial (Sylow 5 G) := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [g_card_sylow_five h120 hC hZ]; norm_num)
  obtain ⟨P', hP'⟩ := exists_ne P
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G P P'
  have hg'ker : c * g * c⁻¹ ∈ (psi G).ker := (psi G).normal_ker.conj_mem g hg c
  have hg'P' : c * g * c⁻¹ ∈ (P' : Subgroup G) := hc ▸ conj_mem_smul c (hP ▸ mem_zpowers g)
  have hg'5 : orderOf (c * g * c⁻¹) = 5 := by rw [orderOf_conj', hg5]
  have hzP' : zpowers (c * g * c⁻¹) = P' := by
    apply Subgroup.eq_of_le_of_card_ge ((zpowers_le (H := (P' : Subgroup G))).mpr hg'P')
    rw [card_sylow_eq_pow hK (by norm_num) P', Nat.card_zpowers, hg'5, pow_one]
  have hodd : ∀ y : G, orderOf y = 5 → y ∈ (signHom G).ker := fun y hy ↦
    g_mem_A_of_odd (by rw [hy]; decide)
  set x : (signHom G).ker := ⟨g, hodd g hg5⟩
  set y : (signHom G).ker := ⟨c * g * c⁻¹, hodd _ hg'5⟩
  obtain ⟨Q⟩ : Nonempty (Sylow 2 (signHom G).ker) := inferInstance
  have hQ : Nat.card Q = 4 := card_sylow_eq_pow (by rw [h60]; norm_num : Nat.card _ = 2 ^ 2 * 15)
    (by norm_num) Q
  have hxN : ∀ q ∈ (Q : Subgroup (signHom G).ker), x * q * x⁻¹ ∈ (Q : Subgroup _) :=
    fun q hq ↦ conj_mem_of_smul_eq (psi_fix h120 hC hZ hg x rfl Q) hq
  have hyN : ∀ q ∈ (Q : Subgroup (signHom G).ker), y * q * y⁻¹ ∈ (Q : Subgroup _) :=
    fun q hq ↦ conj_mem_of_smul_eq (psi_fix h120 hC hZ hg'ker y rfl Q) hq
  have key := zpowers_eq_of_normalize h60 hCA hQ (x := x) (y := y)
    (by rw [← Subgroup.orderOf_coe]; exact hg5) (by rw [← Subgroup.orderOf_coe]; exact hg'5)
    hxN hyN
  have key' := congrArg (Subgroup.map (signHom G).ker.subtype) key
  simp only [MonoidHom.map_zpowers] at key'
  apply hP'
  exact (Sylow.ext (hP.trans (key'.trans hzP'))).symm

theorem g_ker_no_three {g : G} (hg : g ∈ (psi G).ker) (hg3 : orderOf g = 3) : False := by
  have h60 := g_card_A h120 hC hZ
  have hCA := g_hC_A h120 hC hZ
  have hK : Nat.card G = 3 ^ 1 * 40 := by rw [h120]; norm_num
  obtain ⟨Pg, hPg⟩ := exists_sylow_eq_zpowers hK (by norm_num) (x := g) (by rw [hg3, pow_one])
  have hall : ∀ x : (signHom G).ker, orderOf x = 3 → (x : G) ∈ (psi G).ker := by
    intro x hx
    have hx' : orderOf (x : G) = 3 := by rw [Subgroup.orderOf_coe, hx]
    obtain ⟨Px, hPx⟩ := exists_sylow_eq_zpowers hK (by norm_num) (x := (x : G))
      (by rw [hx', pow_one])
    obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G Pg Px
    have hg'ker : c * g * c⁻¹ ∈ (psi G).ker := (psi G).normal_ker.conj_mem g hg c
    have hg'P : c * g * c⁻¹ ∈ (Px : Subgroup G) := hc ▸ conj_mem_smul c (hPg ▸ mem_zpowers g)
    have hg'3 : orderOf (c * g * c⁻¹) = 3 := by rw [orderOf_conj', hg3]
    have hz : zpowers (c * g * c⁻¹) = Px := by
      apply Subgroup.eq_of_le_of_card_ge ((zpowers_le (H := (Px : Subgroup G))).mpr hg'P)
      rw [card_sylow_eq_pow hK (by norm_num) Px, Nat.card_zpowers, hg'3, pow_one]
    have hxz : (x : G) ∈ zpowers (c * g * c⁻¹) := by rw [hz, hPx]; exact mem_zpowers _
    exact (zpowers_le (H := (psi G).ker)).mpr hg'ker hxz
  obtain ⟨Q⟩ : Nonempty (Sylow 2 (signHom G).ker) := inferInstance
  obtain ⟨x, hx3, hxQ⟩ := sixty_exists_not_normalize h60 hCA Q
  exact hxQ (psi_fix h120 hC hZ (hall x hx3) x rfl Q)

theorem g_ker_pow_eight {g : G} (hg : g ∈ (psi G).ker) : g ^ 8 = 1 := by
  have hpos : 0 < orderOf g := orderOf_pos g
  have h120d : orderOf g ∣ 120 := h120 ▸ orderOf_dvd_natCard g
  have h3 : ¬ 3 ∣ orderOf g := by
    intro h3
    exact g_ker_no_three h120 hC hZ (pow_mem hg _) (orderOf_pow_orderOf_div hpos.ne' h3)
  have h5 : ¬ 5 ∣ orderOf g := by
    intro h5
    exact g_ker_no_five h120 hC hZ (pow_mem hg _) (orderOf_pow_orderOf_div hpos.ne' h5)
  have hcop : Nat.Coprime (orderOf g) 15 := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num]
    exact Nat.Coprime.mul_right
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3))
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5))
  have h8 : orderOf g ∣ 8 := hcop.dvd_of_dvd_mul_right (by simpa using h120d)
  exact orderOf_dvd_iff_pow_eq_one.mp h8

theorem g_ker_trivial : (psi G).ker = ⊥ := by
  have h60 := g_card_A h120 hC hZ
  have hCA := g_hC_A h120 hC hZ
  set M : Subgroup G := (psi G).ker ⊓ (signHom G).ker with hMdef
  have hMA : M ≤ (signHom G).ker := inf_le_right
  set L := M.subgroupOf (signHom G).ker
  have hLN : L.Normal := (Subgroup.normal_subgroupOf_iff hMA).mpr fun h k hh _ ↦
    (Subgroup.normal_inf_normal _ _).conj_mem h hh k
  have hLp : IsPGroup 2 L := by
    intro x
    refine ⟨3, ?_⟩
    have hxM : (((x : (signHom G).ker)) : G) ∈ M := Subgroup.mem_subgroupOf.mp x.2
    have h8 := g_ker_pow_eight h120 hC hZ hxM.1
    rw [← orderOf_dvd_iff_pow_eq_one] at h8 ⊢
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe] at h8
    simpa using h8
  have hLcard := sixty_card_normal_two h60 hCA L hLp
  have hLM : Nat.card L = Nat.card M :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMA).toEquiv
  rw [hLM] at hLcard
  have hMbot : M = ⊥ := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hLcard with h | h
    · exact Subgroup.card_eq_one.mp h
    · exact (g_normal_card_two h120 hC hZ M h).elim
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  by_contra h1
  have hgA : g ∉ (signHom G).ker := by
    intro hgA
    have : g ∈ M := ⟨hg, hgA⟩
    rw [hMbot, Subgroup.mem_bot] at this
    exact h1 this
  have hsg : signHom G g = -1 := by
    rcases Int.units_eq_one_or (signHom G g) with h | h
    · exact (hgA (MonoidHom.mem_ker.mpr h)).elim
    · exact h
  have hM1 : ∀ w ∈ (psi G).ker, signHom G w = 1 → w = 1 := by
    intro w hw hs
    have : w ∈ M := ⟨hw, MonoidHom.mem_ker.mpr hs⟩
    rwa [hMbot, Subgroup.mem_bot] at this
  have hg2 : g ^ 2 = 1 := hM1 _ (pow_mem hg 2) (by rw [map_pow, hsg]; decide)
  have hord : orderOf g = 2 := orderOf_eq_prime hg2 h1
  apply g_no_central_involution h120 hC hZ hord
  intro c
  have hc : c * g * c⁻¹ ∈ (psi G).ker := (psi G).normal_ker.conj_mem g hg c
  have hw := hM1 ((c * g * c⁻¹)⁻¹ * g) (mul_mem (inv_mem hc) hg) (by
    simp only [map_mul, map_inv, hsg]
    rw [mul_comm (signHom G c), mul_assoc, mul_inv_cancel, mul_one]
    decide)
  have : c * g * c⁻¹ = g := (inv_mul_eq_one.mp hw)
  exact mul_inv_eq_iff_eq_mul.mp this

/-- **`G ≅ S₅`.** -/
theorem bring_equiv : Nonempty (G ≃* Equiv.Perm (Fin 5)) := by
  have h60 := g_card_A h120 hC hZ
  have hCA := g_hC_A h120 hC hZ
  have h5 : Nat.card (Sylow 2 (signHom G).ker) = 5 := sixty_card_sylow_two h60 hCA
  have inj : Function.Injective (psi G) :=
    (MonoidHom.ker_eq_bot_iff _).mp (g_ker_trivial h120 hC hZ)
  have bij := inj.bijective_of_nat_card_le (by rw [Nat.card_perm, h5, h120]; decide)
  have := Fintype.ofFinite (Sylow 2 (signHom G).ker)
  have e₂ : Sylow 2 (signHom G).ker ≃ Fin 5 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, h5])
  exact ⟨(MulEquiv.ofBijective (psi G) bij).trans e₂.permCongrHom⟩

end OneTwenty

end Paper60.Bring

#print axioms Paper60.Bring.bring_equiv
