import Paper60.NextCountsWork.GeoS5
import Paper60.NextCountsWork.Perm5
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero

/-! # The order-120 case: the overgroup `K ⊇ S` of order `24`

Fix `ψ : Aut(F/ℂ) ≃* S₅` (`GeoS5.autEquivS5`).

* `fx_T`, `fx_D`, `fx_le6`: a transposition fixes `6` places, a double transposition `2`
  (Klein-group Lefschetz), and every nontrivial element at most `6`, with equality only for
  transpositions.
* `stab_cyclic`: every place stabilizer is cyclic.
* `overgroup120_main`: for `S` of order six with `F^S = ℂ(x)` containing the deck group, after
  normalizing `ψ(δ) = (0 1 2)`, `S`-Lefschetz with genus `0` forces `ψ(S) ⊆ Sym{0,1,2}`;
  `K = ψ⁻¹(Stab 3)`, `P₀` a fixed place of `ψ⁻¹(0 1 2 4)` (stabilizer exactly `⟨(0 1 2 4)⟩`),
  and `k = ψ⁻¹(κ)` moves `S`-ramified places off the `S`-ramification.
-/

namespace Paper60
namespace Level37
namespace Geo

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Subgroup Perm5 Equiv
open scoped IntermediateField

local notation "AF" => CoverField ≃ₐ[ℂ] CoverField
local notation "PL" => Place ℂ CoverField

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false

theorem isT_ne_one : ∀ σ : P5, IsT σ → σ ≠ 1 := by decide +kernel
theorem isD_ne_one : ∀ σ : P5, IsD σ → σ ≠ 1 := by decide +kernel
theorem c3_fix : c3 3 = 3 ∧ c3 4 = 4 := by decide +kernel

theorem ord_eq (ψ : AF ≃* P5) (g : AF) : orderOf (ψ g) = orderOf g :=
  orderOf_injective ψ.toMonoidHom ψ.injective g

theorem fx_of_conj (ψ : AF ≃* P5) {a b : AF} (τ : P5) (h : τ * ψ a * τ⁻¹ = ψ b) :
    fx b = fx a := by
  have : b = ψ.symm τ * a * (ψ.symm τ)⁻¹ := ψ.injective (by
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]; exact h.symm)
  rw [this, fx_conj]

section Finite

open Classical

variable [Finite AF]

/-- Riemann–Hurwitz for an enumerated subgroup, with the genus of the quotient. -/
theorem lef_index_genus {ι : Type*} [Fintype ι] (G : Subgroup AF) (φ : ι → AF)
    (hinj : Function.Injective φ) (hmem : ∀ i, φ i ∈ G) (hsurj : ∀ g ∈ G, ∃ i, φ i = g) :
    (6 : ℤ) = Fintype.card ι * (2 * (genus ℂ (IntermediateField.fixedField G) : ℤ) - 2) +
      ∑ i, if φ i = 1 then 0 else (fx (φ i) : ℤ) := by
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨-, hL⟩ := lefschetz_field G
  let e : ι ≃ G := Equiv.ofBijective (fun i ↦ ⟨φ i, hmem i⟩)
    ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), fun g ↦
      let ⟨i, hi⟩ := hsurj g g.2; ⟨i, Subtype.ext hi⟩⟩
  have hcard : Nat.card G = Fintype.card ι := by
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  rw [hL, hcard, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (e i = 1) ↔ φ i = 1 := Subtype.ext_iff
  by_cases hi : φ i = 1
  · rw [if_pos (h1.mpr hi), if_pos hi]
  · rw [if_neg (mt h1.mp hi), if_neg hi]
    rfl

theorem fx_T (ψ : AF ≃* P5) {g : AF} (hg : IsT (ψ g)) : fx g = 6 := by
  obtain ⟨ρ, hρ3, hρ1, hc⟩ := exists_comm_three (ψ g) hg
  have hz : orderOf g = 2 := by
    rw [← ord_eq ψ]; exact orderOf_eq_prime (by rw [sq]; exact hg.1) (isT_ne_one _ hg)
  have hd : orderOf (ψ.symm ρ) = 3 := by
    rw [← ord_eq ψ, MulEquiv.apply_symm_apply]; exact orderOf_eq_prime hρ3 hρ1
  exact fx_inv_comm hz hd
    (ψ.injective (by rw [map_mul, map_mul, MulEquiv.apply_symm_apply]; exact hc))

theorem fx_D (ψ : AF ≃* P5) {g : AF} (hg : IsD (ψ g)) : fx g = 2 := by
  obtain ⟨hv11, hv22, hv12, hv1, hv2, hv121, hv21, hc2, hc3, -⟩ := facts
  set u := ψ.symm v1 with hu
  set z := ψ.symm v2 with hz
  have hψu : ψ u = v1 := MulEquiv.apply_symm_apply ψ v1
  have hψz : ψ z = v2 := MulEquiv.apply_symm_apply ψ v2
  have huo : orderOf u = 2 := by
    rw [← ord_eq ψ, hψu]; exact orderOf_eq_prime (by rw [sq]; exact hv11) hv1
  have hz2 : z ^ 2 = 1 := ψ.injective (by rw [map_pow, hψz, sq, hv22, map_one])
  have hv2i : v2⁻¹ = v2 := inv_eq_of_mul_eq_one_right hv22
  have hconj : z * u * z⁻¹ = u ^ 1 := ψ.injective (by
    rw [map_mul, map_mul, map_inv, map_pow, hψu, hψz, pow_one, hv2i, ← hv12, mul_assoc, hv22,
      mul_one])
  have hnot : z ∉ zpowers u := fun hm ↦ by
    obtain ⟨k, hk, hkz⟩ := Bring.exists_pow_lt (by rw [huo]; norm_num) hm
    rw [huo] at hk
    interval_cases k
    · rw [pow_zero] at hkz; apply hv2; rw [← hψz, ← hkz, map_one]
    · rw [pow_one] at hkz; apply hv21; rw [← hψz, ← hkz, hψu]
  obtain ⟨γ, h⟩ := lef_semi u z 2 1 huo hz2 hconj hnot
  have hu1 : u ≠ 1 := fun e ↦ hv1 (by rw [← hψu, e, map_one])
  have hz1 : z ≠ 1 := fun e ↦ hv2 (by rw [← hψz, e, map_one])
  have huz1 : u * z ≠ 1 := fun e ↦ hv121 (by rw [← hψu, ← hψz, ← map_mul, e, map_one])
  have fz : fx z = fx u := fx_of_conj ψ (swap 1 2) (by rw [hψu, hψz]; exact hc2)
  have fuz : fx (u * z) = fx u := fx_of_conj ψ (swap 1 3) (by rw [map_mul, hψu, hψz]; exact hc3)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, one_mul, if_true,
    eq_self_iff_true, ↓reduceIte, hu1, hz1, huz1, if_false, zero_add] at h
  rw [fz, fuz] at h
  have hgD : fx g = fx u := by
    obtain ⟨τ, hτ⟩ := conj_v1 (ψ g) hg
    exact (fx_of_conj ψ τ (by rw [hψu]; exact hτ)).symm
  rw [hgD]
  push_cast at h
  omega

theorem fx_le6 (ψ : AF ≃* P5) {g : AF} (hg : g ≠ 1) :
    fx g ≤ 6 ∧ (fx g = 6 → IsT (ψ g)) := by
  have hσ : ψ g ≠ 1 := fun e ↦ hg (ψ.injective (by rw [e, map_one]))
  rcases classify (ψ g) hσ with h | h | h | h | h | h
  · exact ⟨(fx_T ψ h).le, fun _ ↦ h⟩
  · rw [fx_D ψ h]; exact ⟨by norm_num, fun e ↦ absurd e (by norm_num)⟩
  · rw [fx_three (by rw [← ord_eq ψ]; exact orderOf_eq_prime h hσ)]
    exact ⟨by norm_num, fun e ↦ absurd e (by norm_num)⟩
  · have h2 : g ^ 2 ≠ 1 := fun e ↦ (isD_ne_one _ h) (by rw [← map_pow, e, map_one])
    have := fx_le_pow g 2 h2
    rw [fx_D ψ (g := g ^ 2) (by rw [map_pow]; exact h)] at this
    exact ⟨by omega, fun e ↦ absurd e (by omega)⟩
  · rw [fx_eq_zero_of_pow (m := 2) (by rw [← ord_eq ψ, map_pow]; exact orderOf_eq_prime h.1 h.2)]
    exact ⟨by norm_num, fun e ↦ absurd e (by norm_num)⟩
  · rw [fx_five (by rw [← ord_eq ψ]; exact orderOf_eq_prime h hσ)]
    exact ⟨by norm_num, fun e ↦ absurd e (by norm_num)⟩

/-- Place stabilizers are cyclic. -/
theorem stab_cyclic (P : PL) : ∃ c : AF, stabP P = zpowers c := by
  let G : Subgroup AF := ⊤
  obtain ⟨σ, hσ, hσP⟩ := exists_orderOf_eq_ramificationIdx G P
  let c : AF := (galEquiv G σ : G)
  have hord : orderOf c = Place.ramificationIdx (IntermediateField.fixedField G) P := by
    rw [← hσ, Subgroup.orderOf_coe, MulEquiv.orderOf_eq]
  have hcP : P.map c = P := by
    have := hσP
    rw [Place.smul_eq_map] at this
    change P.map ((galEquiv G σ : G) : AF) = P
    rw [coe_galEquiv]
    exact this
  have hcard : Nat.card (stabP P) = Place.ramificationIdx (IntermediateField.fixedField G) P := by
    rw [← card_fix_eq_ramificationIdx G P]
    exact Nat.card_congr
      { toFun := fun h ↦ ⟨⟨h.1, mem_top _⟩, h.2⟩
        invFun := fun h ↦ ⟨h.1.1, h.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine ⟨c, (Subgroup.eq_of_le_of_card_ge ((zpowers_le).mpr hcP) ?_).symm⟩
  rw [Nat.card_zpowers, hord, hcard]

/-- A cyclic group has at most one involution. -/
theorem invol_unique {c a b : AF} (ha : a ∈ zpowers c) (hb : b ∈ zpowers c) (ha2 : a * a = 1)
    (hb2 : b * b = 1) (ha1 : a ≠ 1) (hb1 : b ≠ 1) : a = b := by
  by_contra hab
  let : Fintype (zpowers c) := Fintype.ofFinite _
  have hle := IsCyclic.card_pow_eq_one_le (α := zpowers c) (n := 2) (by norm_num)
  have hsub : ({1, ⟨a, ha⟩, ⟨b, hb⟩} : Finset (zpowers c)) ⊆
      Finset.univ.filter (fun y : zpowers c ↦ y ^ 2 = 1) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | rfl | rfl
    · exact one_pow 2
    · exact Subtype.ext (by rw [SubgroupClass.coe_pow, sq]; exact ha2)
    · exact Subtype.ext (by rw [SubgroupClass.coe_pow, sq]; exact hb2)
  have hcard : ({1, ⟨a, ha⟩, ⟨b, hb⟩} : Finset (zpowers c)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro e; exact hab (congrArg Subtype.val e)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e ↦ ha1 (congrArg Subtype.val e).symm, fun e ↦ hb1 (congrArg Subtype.val e).symm⟩
  have := Finset.card_le_card hsub
  omega

end Finite

/-- **The order-120 case.** -/
theorem overgroup120_main (h120 : Nat.card (Analytic.Aut H) = 120)
    (S : Subgroup AF) (x : CoverField) (hS : Nat.card S = 6)
    (hE : IntermediateField.fixedField S = ℂ⟮x⟯)
    (hdeck : ∀ d : CoverField ≃ₐ[BaseField] CoverField, d.restrictScalars ℂ ∈ S) :
    ∃ K : Subgroup AF, S ≤ K ∧ Nat.card K = 24 ∧
      (∃ P₀ : PL, (∀ s : S, P₀.map (s : AF) = P₀ → s = 1) ∧
        Nat.card {k : K // P₀.map (k : AF) = P₀} = 4) ∧
      ∀ P : PL, (∃ s : S, s ≠ 1 ∧ P.map (s : AF) = P) →
        ∃ k : K, ∀ s : S, (P.map (k : AF)).map (s : AF) = P.map (k : AF) → s = 1 := by
  classical
  haveI : Finite AF := Finite.of_injective _ autField.symm.injective
  obtain ⟨ψ0⟩ := autEquivS5 h120
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hq3, hq4, hqD, hq2, -, -⟩ := facts
  -- an element of order three of the deck group
  obtain ⟨δ, hδS, hδ3⟩ : ∃ δ : AF, δ ∈ S ∧ orderOf δ = 3 := by
    haveI : FiniteDimensional BaseField CoverField :=
      Module.finite_of_finrank_pos (by rw [finrank_coverField]; norm_num)
    haveI := isGalois_cover
    obtain ⟨d₀, hd₀⟩ := exists_prime_orderOf_dvd_card'
      (G := CoverField ≃ₐ[BaseField] CoverField) 3
      (by rw [IsGalois.card_aut_eq_finrank, finrank_coverField])
    refine ⟨d₀.restrictScalars ℂ, hdeck d₀, ?_⟩
    let ρ : (CoverField ≃ₐ[BaseField] CoverField) →* AF :=
      { toFun := fun t ↦ t.restrictScalars ℂ, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    exact (orderOf_injective ρ (AlgEquiv.restrictScalars_injective ℂ) d₀).trans hd₀
  have hδ3' : δ ^ 3 = 1 := by have := pow_orderOf_eq_one δ; rwa [hδ3] at this
  have hψ0δ : ψ0 δ ^ 3 = 1 := by rw [← map_pow, hδ3', map_one]
  have hψ0δ1 : ψ0 δ ≠ 1 := fun e ↦ by
    have : δ = 1 := ψ0.injective (by rw [e, map_one])
    rw [this, orderOf_one] at hδ3; norm_num at hδ3
  obtain ⟨τ, hτ⟩ := conj_c3 (ψ0 δ) hψ0δ hψ0δ1
  -- the normalized identification
  set ψ : AF ≃* P5 := ψ0.trans (MulAut.conj τ) with hψdef
  have hψδ : ψ δ = c3 := hτ
  -- the structure of `S`
  obtain ⟨s, hsS, hsD⟩ : ∃ s ∈ S, s ∉ zpowers δ := by
    by_contra hcon
    push_neg at hcon
    have := Subgroup.card_le_of_le (show S ≤ zpowers δ from hcon)
    rw [hS, Nat.card_zpowers, hδ3] at this
    norm_num at this
  let φ : Fin 3 × Fin 2 → AF := fun p ↦ s ^ (p.2 : ℕ) * δ ^ (p.1 : ℕ)
  have hmemz : ∀ a b : ℕ, δ ^ a = s * δ ^ b → False := fun a b hab ↦ hsD (by
    have : s = δ ^ a * (δ ^ b)⁻¹ := by rw [hab]; group
    rw [this]
    exact mul_mem (pow_mem (mem_zpowers δ) a) (inv_mem (pow_mem (mem_zpowers δ) b)))
  have hφinj : Function.Injective φ := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [φ] at h
    have hj := j.isLt
    have hj' := j'.isLt
    have hii : ∀ a b : Fin 3, δ ^ (a : ℕ) = δ ^ (b : ℕ) → a = b := fun a b hab ↦
      Fin.ext (pow_injOn_Iio_orderOf (by rw [hδ3]; exact a.isLt) (by rw [hδ3]; exact b.isLt) hab)
    rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by omega) with e | e <;>
      rcases (show (j' : ℕ) = 0 ∨ (j' : ℕ) = 1 by omega) with e' | e' <;>
      rw [e, e'] at h <;> simp only [pow_zero, pow_one, one_mul] at h
    · exact Prod.ext (hii i i' h) (Fin.ext (e.trans e'.symm))
    · exact (hmemz _ _ h).elim
    · exact (hmemz _ _ h.symm).elim
    · exact Prod.ext (hii i i' (mul_left_cancel h)) (Fin.ext (e.trans e'.symm))
  have hφS : ∀ p, φ p ∈ S := fun p ↦ mul_mem (pow_mem hsS _) (pow_mem hδS _)
  have hφsurj : ∀ g ∈ S, ∃ p, φ p = g := by
    let φS : Fin 3 × Fin 2 → S := fun p ↦ ⟨φ p, hφS p⟩
    have hinj : Function.Injective φS := fun a b hab ↦ hφinj (congrArg Subtype.val hab)
    have hbij := hinj.bijective_of_nat_card_le
      (by rw [hS, Nat.card_prod, Nat.card_fin, Nat.card_fin])
    intro g hg
    obtain ⟨p, hp⟩ := hbij.2 ⟨g, hg⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  -- Lefschetz for `S`, whose quotient `ℂ(x)` has genus zero
  have hL := lef_index_genus S φ hφinj hφS hφsurj
  rw [hE, genus_adjoin_simple_eq_zero, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hL
  have hne : ∀ b : ℕ, s * δ ^ b ≠ 1 := fun b e ↦ hmemz 0 b (by rw [pow_zero, e])
  have hδ1 : δ ≠ 1 := fun e ↦ by rw [e, orderOf_one] at hδ3; norm_num at hδ3
  have hδ21 : δ ^ 2 ≠ 1 := pow_ne_one' hδ3 2 (by norm_num) (by norm_num)
  have f1 : fx δ = 0 := fx_three hδ3
  have f2 : fx (δ ^ 2) = 0 := fx_three (by rw [orderOf_pow_eq hδ3 2 (by norm_num)]; rfl)
  have hs1 : s ≠ 1 := by simpa using hne 0
  have hsd1 : s * δ ≠ 1 := by simpa using hne 1
  have hsd2 : s * δ ^ 2 ≠ 1 := hne 2
  simp only [φ, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Fin.val_zero,
    Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul, mul_one, if_true, eq_self_iff_true,
    ↓reduceIte, hδ1, hδ21, hs1, hsd1, hsd2, if_false, f1, f2] at hL
  obtain ⟨a1, b1⟩ := fx_le6 ψ hs1
  obtain ⟨a2, b2⟩ := fx_le6 ψ hsd1
  obtain ⟨a3, b3⟩ := fx_le6 ψ hsd2
  have T1 := b1 (by push_cast at hL; omega)
  have T2 := b2 (by push_cast at hL; omega)
  have T3 := b3 (by push_cast at hL; omega)
  rw [map_mul, hψδ] at T2
  rw [map_mul, map_pow, hψδ, sq] at T3
  obtain ⟨hs3, hs4⟩ := sym3 (ψ s) T1 T2 T3
  have hS34 : ∀ g ∈ S, ψ g 3 = 3 ∧ ψ g 4 = 4 := by
    intro g hg
    obtain ⟨⟨i, j⟩, rfl⟩ := hφsurj g hg
    simp only [φ, map_mul, map_pow, hψδ, Perm.mul_apply]
    exact ⟨by rw [Perm.pow_apply_eq_self_of_apply_eq_self c3_fix.1,
        Perm.pow_apply_eq_self_of_apply_eq_self hs3],
      by rw [Perm.pow_apply_eq_self_of_apply_eq_self c3_fix.2,
        Perm.pow_apply_eq_self_of_apply_eq_self hs4]⟩
  -- `K = ψ⁻¹ (Stab 3)`
  let K : Subgroup AF := (MulAction.stabilizer P5 (3 : Fin 5)).comap ψ.toMonoidHom
  have hmemK : ∀ g, g ∈ K ↔ ψ g 3 = 3 := fun g ↦ Iff.rfl
  have hK24 : Nat.card K = 24 := by
    rw [← card_fix3, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquiv ψ.toEquiv fun g ↦ hmemK g)
  have hSK : S ≤ K := fun g hg ↦ (hmemK g).mpr (hS34 g hg).1
  -- the place `P₀`
  set g4 := ψ.symm q4 with hg4
  have hψg4 : ψ g4 = q4 := MulEquiv.apply_symm_apply ψ q4
  have hg4o : orderOf g4 = 4 := by
    rw [← ord_eq ψ, hψg4]
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := q4) (by norm_num; exact hq2)
      (by norm_num; exact hq4)
    rw [this]
    norm_num
  have hg421 : g4 ^ 2 ≠ 1 := fun e ↦ hq2 (by rw [← hψg4, ← map_pow, e, map_one])
  have hfx42 : fx (g4 ^ 2) = 2 := fx_D ψ (by rw [map_pow, hψg4]; exact hqD)
  have hle := fx_le_pow g4 2 hg421
  obtain ⟨γ, hL4⟩ := lef_cyclic g4 4 hg4o
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, ↓reduceIte, if_true,
    eq_self_iff_true, zero_add] at hL4
  simp only [pow_ne_one' hg4o 1 (by norm_num) (by norm_num),
    pow_ne_one' hg4o 2 (by norm_num) (by norm_num), pow_ne_one' hg4o 3 (by norm_num) (by norm_num),
    ↓reduceIte, if_false] at hL4
  rw [pow_one, fx_pow_coprime (k := 3) (k' := 3) hg4o (by norm_num), hfx42] at hL4
  rw [hfx42] at hle
  have hfx4 : fx g4 = 2 := by push_cast at hL4; omega
  obtain ⟨P₀, hP₀⟩ : {P : PL | P.map g4 = P}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by change fx g4 ≠ 0; omega)
  obtain ⟨c, hc⟩ := stab_cyclic P₀
  have hg4c : g4 ∈ zpowers c := by rw [← hc]; exact hP₀
  have hco : orderOf c = 4 := by
    have h1 := orderOf_dvd_of_mem_zpowers hg4c
    rw [hg4o] at h1
    rcases exponent (ψ c) with e | e | e
    · have h2 : orderOf c ∣ 4 := by rw [← ord_eq ψ]; exact orderOf_dvd_of_pow_eq_one e
      exact Nat.dvd_antisymm h2 h1
    · have h2 : orderOf c ∣ 5 := by rw [← ord_eq ψ]; exact orderOf_dvd_of_pow_eq_one e
      exact absurd (dvd_trans h1 h2) (by norm_num)
    · have h2 : orderOf c ∣ 6 := by rw [← ord_eq ψ]; exact orderOf_dvd_of_pow_eq_one e
      exact absurd (dvd_trans h1 h2) (by norm_num)
  have hstab : stabP P₀ = zpowers g4 := by
    rw [hc]
    symm
    exact Subgroup.eq_of_le_of_card_ge ((zpowers_le).mpr hg4c)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hco, hg4o])
  have hpow : ∀ h ∈ stabP P₀, ∃ k < 4, ψ h = q4 ^ k := by
    intro h hh
    rw [hstab] at hh
    obtain ⟨k, hk, rfl⟩ := Bring.exists_pow_lt (by rw [hg4o]; norm_num) hh
    rw [hg4o] at hk
    exact ⟨k, hk, by rw [map_pow, hψg4]⟩
  refine ⟨K, hSK, hK24, ⟨P₀, ?_, ?_⟩, ?_⟩
  · rintro ⟨t, htS⟩ ht
    obtain ⟨k, hk, hψk⟩ := hpow t ht
    have h4 := (hS34 t htS).2
    rw [hψk] at h4
    have := q4_pow k hk h4
    exact Subtype.ext (show t = 1 from ψ.injective (by rw [hψk, this, map_one]))
  · have e : Nat.card {k : K // P₀.map (k : AF) = P₀} = Nat.card (stabP P₀) :=
      Nat.card_congr
        { toFun := fun k ↦ ⟨k.1.1, k.2⟩
          invFun := fun h ↦ ⟨⟨h.1, (hmemK h.1).mpr (by
            obtain ⟨k, -, hk⟩ := hpow h.1 h.2
            rw [hk]
            exact Perm.pow_apply_eq_self_of_apply_eq_self hq3 k)⟩, h.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [e, hstab, Nat.card_zpowers, hg4o]
  · rintro P ⟨⟨s0, hs0S⟩, hs01, hs0P⟩
    have hs01' : s0 ≠ 1 := fun e ↦ hs01 (Subtype.ext e)
    have hσ01 : ψ s0 ≠ 1 := fun e ↦ hs01' (ψ.injective (by rw [e, map_one]))
    obtain ⟨h3, h4⟩ := hS34 s0 hs0S
    have hs0P' : P.map s0 = P := hs0P
    have hs0inv : ψ s0 * ψ s0 = 1 := by
      rcases sym3_order (ψ s0) h3 h4 hσ01 with e | e
      · exact e
      · exact (no_fix_three (by rw [← ord_eq ψ]; exact orderOf_eq_prime e hσ01) P hs0P').elim
    obtain ⟨κ, hκ3, hκ4⟩ := exists_kappa (ψ s0) h3 h4 hs0inv hσ01
    set k := ψ.symm κ with hk
    have hψk : ψ k = κ := MulEquiv.apply_symm_apply ψ κ
    refine ⟨⟨k, (hmemK k).mpr (by rw [hψk]; exact hκ3)⟩, ?_⟩
    rintro ⟨t, htS⟩ ht
    by_contra ht1
    have ht1' : t ≠ 1 := fun e ↦ ht1 (Subtype.ext e)
    have hσt1 : ψ t ≠ 1 := fun e ↦ ht1' (ψ.injective (by rw [e, map_one]))
    obtain ⟨t3, t4⟩ := hS34 t htS
    have e0 : (P.map k).map t = P.map k := ht
    set w := k⁻¹ * t * k with hw
    have hwP : P.map w = P := by rw [hw, pm_mul, pm_mul, e0, pm_inv_pm]
    have hψw : ψ w = κ⁻¹ * ψ t * κ := by rw [hw, map_mul, map_mul, map_inv, hψk]
    rcases sym3_order (ψ t) t3 t4 hσt1 with e | e
    · obtain ⟨c', hc'⟩ := stab_cyclic P
      have hwc : w ∈ zpowers c' := by rw [← hc']; exact hwP
      have hs0c : s0 ∈ zpowers c' := by rw [← hc']; exact hs0P'
      have hww : w * w = 1 := ψ.injective (by
        rw [map_mul, hψw, map_one]
        calc κ⁻¹ * ψ t * κ * (κ⁻¹ * ψ t * κ) = κ⁻¹ * (ψ t * ψ t) * κ := by group
          _ = 1 := by rw [e]; group)
      have hss : s0 * s0 = 1 := ψ.injective (by rw [map_mul, hs0inv, map_one])
      have hw1 : w ≠ 1 := fun e1 ↦ hσt1 (by
        have : ψ w = 1 := by rw [e1, map_one]
        rw [hψw] at this
        calc ψ t = κ * (κ⁻¹ * ψ t * κ) * κ⁻¹ := by group
          _ = 1 := by rw [this]; group)
      have hws := invol_unique hwc hs0c hww hss hw1 hs01'
      have : ψ t = κ * ψ s0 * κ⁻¹ := by
        rw [← hws, hψw]; group
      exact hκ4 (by rw [← this]; exact t4)
    · have ho : orderOf (ψ w) = 3 := by
        rw [hψw]
        have := Bring.orderOf_conj' κ⁻¹ (ψ t)
        rw [inv_inv] at this
        rw [this]
        exact orderOf_eq_prime e hσt1
      exact no_fix_three (by rw [← ord_eq ψ]; exact ho) P hwP

end Geo
end Level37
end Paper60

#print axioms Paper60.Level37.Geo.fx_le6
#print axioms Paper60.Level37.Geo.stab_cyclic
#print axioms Paper60.Level37.Geo.overgroup120_main
