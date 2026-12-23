import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.IntervalCases

/-! # A Sylow subgroup criterion for groups of order 120

The conjugation action on six Sylow subgroups has image of order 30 or 60.
Its elements of order three have no fixed points. This rules out order 30
by passing to the sign kernel of order 15, whose normal Sylow 5-subgroup
has a unique fixed point. In order 60, a six-cycle again gives an image
subgroup of order 30 by taking the sign kernel.
-/

namespace Paper60.SectionEight.Diamond120

open Subgroup MulAction Equiv.Perm

private theorem card_sign_ker {A : Type*} [Group A] (s : A →* ℤˣ)
    {a : A} (ha : s a = -1) : Nat.card s.ker * 2 = Nat.card A := by
  rw [← Fintype.card_units_int, ← Nat.card_eq_fintype_card]
  apply card_ker_mul_card_of_surjective
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨a, ha⟩

private theorem factorization_five_mul {n : ℕ} (hn : n ≠ 0) (hd : ¬ 5 ∣ n) :
    (n * 5).factorization 5 = 1 := by
  rw [Nat.factorization_mul hn (by decide), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hd, Nat.Prime.factorization_self (by decide : Nat.Prime 5),
    zero_add]

private theorem no_order_fifteen {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 6) (H : Subgroup (Equiv.Perm X))
    (hf : ∀ a : H, orderOf a = 3 → ∀ x : X, (a : Equiv.Perm X) x ≠ x)
    (hH : Nat.card H = 15) : False := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (hH ▸ by decide)
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (hH ▸ by decide)
  let P := Sylow.ofCard (p := 5) (zpowers b) (by rw [Nat.card_zpowers, hb, hH, show 15 = 3 * 5 by decide,
      factorization_five_mul (by decide) (by decide), pow_one])
  have hP : Nat.card P = 5 := (Nat.card_zpowers b).trans hb
  have hi := P.toSubgroup.index_mul_card
  rw [hH, hP] at hi
  have hd := P.card_dvd_index
  have hm := card_sylow_modEq_one 5 H
  change Nat.card (Sylow 5 H) % 5 = 1 % 5 at hm
  have he : Nat.card (Sylow 5 H) = 1 := by
    have hh := Nat.le_of_dvd (show 0 < P.toSubgroup.index by omega) hd
    omega
  let : Subsingleton (Sylow 5 H) := (Nat.card_eq_one_iff_unique.mp he).1
  let : (zpowers b).Normal := P.normal_of_subsingleton
  let σ : Equiv.Perm X := b
  have hb' : orderOf σ = 5 := (orderOf_injective H.subtype Subtype.coe_injective b).trans hb
  have hc : σ.IsCycle := isCycle_of_prime_order' (hb' ▸ by decide) (by rw [hX, hb']; decide)
  have hsupport : σ.support.card = 5 := hc.orderOf.symm.trans hb'
  have hone : σ.supportᶜ.card = 1 := by rw [Finset.card_compl, hX, hsupport]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hone
  have hx' : σ x = x := by
    have : x ∈ σ.supportᶜ := by simp [hx]
    simpa [mem_support] using this
  have hconj : a⁻¹ * b * a ∈ zpowers b := by
    simpa [mul_assoc] using (inferInstance : (zpowers b).Normal).conj_mem b (mem_zpowers b) a⁻¹
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hconj
  have heq : ((a : Equiv.Perm X)⁻¹ * σ * (a : Equiv.Perm X)) x = x := by
    rw [← show σ ^ k = (a : Equiv.Perm X)⁻¹ * σ * (a : Equiv.Perm X) from
      by simpa [σ] using congrArg (fun u : H => (u : Equiv.Perm X)) hk]
    exact zpow_apply_eq_self_of_apply_eq_self hx' k
  have hxa : σ ((a : Equiv.Perm X) x) = (a : Equiv.Perm X) x := by
    simpa [Equiv.Perm.mul_apply] using congrArg (a : Equiv.Perm X) heq
  have : (a : Equiv.Perm X) x ∈ σ.supportᶜ := by simpa [mem_support] using hxa
  exact hf a ha x (by simpa [hx] using this)

private theorem no_order_thirty {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 6) (H : Subgroup (Equiv.Perm X))
    (hf : ∀ a : H, orderOf a = 3 → ∀ x : X, (a : Equiv.Perm X) x ≠ x)
    (hH : Nat.card H = 30) : False := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (hH ▸ by decide)
  let σ : Equiv.Perm X := b
  have hb' : orderOf σ = 5 := (orderOf_injective H.subtype Subtype.coe_injective b).trans hb
  have hc : σ.IsCycle := isCycle_of_prime_order' (hb' ▸ by decide) (by rw [hX, hb']; decide)
  have hsupport : σ.support.card = 5 := hc.orderOf.symm.trans hb'
  obtain ⟨x, hx, _⟩ := hc
  let : MulAction H X := MulAction.compHom X H.subtype
  have hle : 5 ≤ Nat.card (orbit H x) := by
    rw [← hsupport, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective
      (fun y : σ.support => (⟨y, by
        obtain ⟨i, hi⟩ := (show σ.IsCycle from isCycle_of_prime_order'
          (hb' ▸ by decide) (by rw [hX, hb']; decide)).exists_pow_eq hx (mem_support.mp y.2)
        refine ⟨b ^ i, ?_⟩
        change ((↑(b ^ i) : Equiv.Perm X) x) = y
        simpa [σ] using hi⟩ : orbit H x))
      (fun u v huv => Subtype.ext (congrArg (fun z : orbit H x => (z : X)) huv))
  have hstab (y : X) : ¬ 3 ∣ Nat.card (stabilizer H y) := by
    intro hd
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := stabilizer H y) 3 hd
    exact hf a.1 ((orderOf_injective (stabilizer H y).subtype Subtype.coe_injective a).trans ha)
      y a.2
  have horb : Nat.card (orbit H x) * Nat.card (stabilizer H x) = 30 := by
    rw [← Nat.card_prod, Nat.card_congr (orbitProdStabilizerEquivGroup H x), hH]
  have hbound : Nat.card (orbit H x) ≤ 6 := by
    rw [← hX, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have horb6 : Nat.card (orbit H x) = 6 := by
    have hs := hstab x
    interval_cases q : Nat.card (orbit H x)
    · exact False.elim (hs (by omega))
    · rfl
  have htop : orbit H x = Set.univ := by
    by_contra hn
    obtain ⟨y, hy⟩ : ∃ y : X, y ∉ orbit H x := by
      simpa [Set.eq_univ_iff_forall] using hn
    have := Fintype.card_lt_of_injective_of_notMem
      (f := (Subtype.val : orbit H x → X)) Subtype.val_injective (b := y)
      (by simpa [Set.mem_range] using hy)
    rw [← Nat.card_eq_fintype_card, horb6, hX] at this
    omega
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (hH ▸ by decide)
  let τ : Equiv.Perm X := a
  have ha' : orderOf τ = 2 := (orderOf_injective H.subtype Subtype.coe_injective a).trans ha
  have hsupp : τ.support = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro y
    rw [mem_support]
    intro hy
    obtain ⟨g, hg⟩ : y ∈ orbit H x := htop ▸ Set.mem_univ y
    change g • x = y at hg
    have ht : g⁻¹ * a * g ∈ stabilizer H x := by
      change g⁻¹ • (a • (g • x)) = x
      rw [hg, show a • y = y from hy, ← hg, inv_smul_smul]
    have horder : orderOf (g⁻¹ * a * g) = 2 := by
      simpa [MulAut.conj_apply, mul_assoc] using (orderOf_injective
        (MulAut.conj g⁻¹).toMonoidHom (MulAut.conj g⁻¹).injective a).trans ha
    have hd := (stabilizer H x).orderOf_dvd_natCard ht
    rw [horder] at hd
    rw [horb6] at horb
    omega
  have hs : sign τ = -1 := by
    rw [sign_of_pow_two_eq_one (by rw [← ha', pow_orderOf_eq_one]), τ.card_fixedPoints, sum_cycleType, hsupp, Finset.card_univ, hX]
    decide
  let s := (sign : Equiv.Perm X →* ℤˣ).comp H.subtype
  let K := s.ker.map H.subtype
  have hK : Nat.card K = 15 := by
    rw [card_map_of_injective H.subtype_injective]
    have := card_sign_ker s hs
    omega
  apply no_order_fifteen hX K _ hK
  intro v hv y
  have hvH : (v : Equiv.Perm X) ∈ H := map_subtype_le _ v.2
  let vH : H := ⟨v, hvH⟩
  exact hf vH (by
    rw [← orderOf_injective H.subtype Subtype.coe_injective vH]
    exact (orderOf_injective K.subtype Subtype.coe_injective v).trans hv) y

private theorem sign_of_order_six {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 6) {σ : Equiv.Perm X} (hσ : orderOf σ = 6)
    (hf : ∀ x, (σ ^ 2) x ≠ x) : sign σ = -1 := by
  classical
  have hne : σ ^ 3 ≠ 1 := by
    rw [ne_eq, ← orderOf_dvd_iff_pow_eq_one, hσ]
    decide
  obtain ⟨x, hx⟩ : ∃ x, (σ ^ 3) x ≠ x := by
    by_contra! h
    exact hne (Equiv.ext h)
  let c := σ.cycleOf x
  have hx' : σ x ≠ x := fun h => hx (pow_apply_eq_self_of_apply_eq_self h _)
  have hc : c.IsCycle := isCycle_cycleOf _ hx'
  have hd := orderOf_cycleOf_dvd_orderOf σ x
  change orderOf c ∣ orderOf σ at hd
  rw [hσ] at hd
  have h2 : ¬ orderOf c ∣ 2 := fun h => hf x (by
    rw [← cycleOf_pow_apply_self, show c ^ 2 = 1 from orderOf_dvd_iff_pow_eq_one.mp h]
    rfl)
  have h3 : ¬ orderOf c ∣ 3 := fun h => hx (by
    rw [← cycleOf_pow_apply_self, show c ^ 3 = 1 from orderOf_dvd_iff_pow_eq_one.mp h]
    rfl)
  have ho : orderOf c = 6 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases n : orderOf c <;> simp_all
  have hu : c.support = Finset.univ := Finset.eq_univ_of_card _ (hc.orderOf.symm.trans (ho.trans hX.symm))
  have he : c = σ := by
    ext y
    have hy : y ∈ c.support := by simp [hu]
    have hxy := (mem_support_cycleOf_iff.mp hy).1
    exact hxy.cycleOf_apply
  rw [← he, hc.sign, hu, Finset.card_univ, hX]
  decide

/-- In a group of order 120, a central involution and an element of order 12
force the Sylow 5-subgroup to be normal. -/
theorem normal {G : Type*} [Group G] [Finite G] (hg : Nat.card G = 120)
    (P : Sylow 5 G) (hz : ∃ z : G, z ∈ center G ∧ orderOf z = 2)
    (he : ∃ a : G, orderOf a = 12) : P.Normal := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let X := Sylow 5 G
  let : Fintype X := Fintype.ofFinite X
  have hp (Q : X) : Nat.card Q = 5 := by
    rw [Q.card_eq_multiplicity, hg, show 120 = 24 * 5 by decide,
      factorization_five_mul (by decide) (by decide), pow_one]
  have hi := P.toSubgroup.index_mul_card
  rw [hp P, hg] at hi
  have hn := P.card_dvd_index
  have hm := card_sylow_modEq_one 5 G
  change Nat.card X % 5 = 1 % 5 at hm
  have hdiv : Nat.card X ∣ 24 := hn.trans (show P.toSubgroup.index ∣ 24 by
    rw [show P.toSubgroup.index = 24 by omega])
  have hx : Nat.card X = 1 ∨ Nat.card X = 6 := by
    have hbound := Nat.le_of_dvd (by decide : 0 < 24) hdiv
    interval_cases q : Nat.card X <;> simp_all
  rcases hx with hx | hx
  · let : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp hx).1
    exact P.normal_of_subsingleton
  exfalso
  have hX : Fintype.card X = 6 := (Nat.card_eq_fintype_card (α := X)).symm.trans hx
  let f := MulAction.toPermHom G X
  let H := f.range
  have hncard (Q : X) : Nat.card (normalizer (Q : Set G)) = 20 := by
    have hh := (normalizer (Q : Set G)).index_mul_card
    rw [← Q.card_eq_index_normalizer, show Nat.card (Sylow 5 G) = 6 from hx, hg] at hh
    omega
  have hk (Q : X) : f.ker ≤ normalizer (Q : Set G) := by
    intro g hg'
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    change f g Q = Q
    rw [MonoidHom.mem_ker.mp hg', one_apply]
  have hnot5 : ¬ 5 ∣ Nat.card f.ker := by
    intro hd
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := f.ker) 5 hd
    have hb' : orderOf (b : G) = 5 :=
      (orderOf_injective f.ker.subtype Subtype.coe_injective b).trans hb
    let B := zpowers (b : G)
    have hB : Nat.card B = 5 := (Nat.card_zpowers _).trans hb'
    have hBp : IsPGroup 5 B := IsPGroup.of_card (n := 1) (by simpa using hB)
    have hBQ (Q : X) : B ≤ Q := by
      apply hBp.sylow_mem_fixedPoints_iff.mp
      apply (B.sylow_mem_fixedPoints_iff).mpr
      exact (zpowers_le.mpr b.2).trans (hk Q)
    have hEq (Q : X) : (Q : Subgroup G) = B :=
      (eq_of_le_of_card_ge (hBQ Q) (by rw [hp Q, hB])).symm
    let : Subsingleton X := ⟨fun Q R => Sylow.ext ((hEq Q).trans (hEq R).symm)⟩
    have : Nat.card X = 1 := Nat.card_unique
    omega
  obtain ⟨z, hz, hz2⟩ := hz
  have hzk : z ∈ f.ker := by
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    intro Q
    exact Sylow.smul_eq_iff_mem_normalizer.mpr (center_le_normalizer (Q : Set G) hz)
  have heven : 2 ∣ Nat.card f.ker := hz2 ▸ f.ker.orderOf_dvd_natCard hzk
  have hkd := (card_dvd_of_le (hk P)).trans (hncard P).dvd
  have hkcard : Nat.card f.ker = 2 ∨ Nat.card f.ker = 4 := by
    have hbound := Nat.le_of_dvd (by decide : 0 < 20) hkd
    interval_cases q : Nat.card f.ker <;> simp_all
  have hprod := card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card H = Nat.card G at hprod
  have hf (a : H) (ha : orderOf a = 3) (Q : X) : (a : Equiv.Perm X) Q ≠ Q := by
    intro hfix
    obtain ⟨g, hg'⟩ := a.2
    have hmem : g ∈ normalizer (Q : Set G) :=
      Sylow.smul_eq_iff_mem_normalizer.mp (by change f g Q = Q; rw [hg', hfix])
    have hd := ((normalizer (Q : Set G)).map f).orderOf_dvd_natCard
      (show (a : Equiv.Perm X) ∈ (normalizer (Q : Set G)).map f from ⟨g, hmem, hg'⟩)
    rw [show orderOf (a : Equiv.Perm X) = 3 from
      (orderOf_injective H.subtype Subtype.coe_injective a).trans ha] at hd
    exact (by decide : ¬ 3 ∣ 20) (hd.trans
      (((normalizer (Q : Set G)).card_map_dvd f).trans (hncard Q).dvd))
  have hk2 : Nat.card f.ker = 2 := by
    rcases hkcard with h | h
    · exact h
    · exact False.elim (no_order_thirty hX H hf (by rw [h, hg] at hprod; omega))
  have hH : Nat.card H = 60 := by rw [hk2, hg] at hprod; omega
  obtain ⟨a, ha⟩ := he
  let b : H := f.rangeRestrict a
  have hd : orderOf b ∣ 12 := (orderOf_map_dvd f.rangeRestrict a).trans ha.dvd
  have hd' : 12 ∣ 2 * orderOf b := by
    have hm' : a ^ orderOf b ∈ f.ker := by
      apply MonoidHom.mem_ker.mpr
      rw [map_pow]
      exact congrArg (fun u : H => (u : Equiv.Perm X)) (pow_orderOf_eq_one b)
    have hv := f.ker.orderOf_dvd_natCard hm'
    rw [hk2] at hv
    have hv' := orderOf_dvd_iff_pow_eq_one.mp hv
    rwa [← pow_mul, mul_comm, ← orderOf_dvd_iff_pow_eq_one, ha] at hv'
  have hb : orderOf b = 6 ∨ orderOf b = 12 := by
    have hbound := Nat.le_of_dvd (by decide : 0 < 12) hd
    interval_cases q : orderOf b <;> simp_all
  obtain ⟨c, hc⟩ : ∃ c : H, orderOf c = 6 := by
    rcases hb with hb | hb
    · exact ⟨b, hb⟩
    · exact ⟨b ^ 2, by rw [orderOf_pow, hb]; decide⟩
  have hsign : sign (c : Equiv.Perm X) = -1 := by
    apply sign_of_order_six hX ((orderOf_injective H.subtype Subtype.coe_injective c).trans hc)
    exact hf (c ^ 2) (by rw [orderOf_pow, hc]; decide)
  let s := (sign : Equiv.Perm X →* ℤˣ).comp H.subtype
  let K := s.ker.map H.subtype
  have hK : Nat.card K = 30 := by
    rw [card_map_of_injective H.subtype_injective]
    have := card_sign_ker s hsign
    omega
  apply no_order_thirty hX K _ hK
  intro v hv Q
  have hvH : (v : Equiv.Perm X) ∈ H := map_subtype_le _ v.2
  let vH : H := ⟨v, hvH⟩
  exact hf vH (by
    rw [← orderOf_injective H.subtype Subtype.coe_injective vH]
    exact (orderOf_injective K.subtype Subtype.coe_injective v).trans hv) Q

end Paper60.SectionEight.Diamond120
