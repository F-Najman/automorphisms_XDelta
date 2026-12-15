import Paper60.AutomorphismLiftingWork.Level48
import Paper60.AutomorphismLiftingWork.L72Six
import Paper60.AutomorphismTables
import Paper60.Gamma0SixtyThree
import NormalizerDelta.IndexComputation

/-! # Every automorphism of the compact analytic `X₀(72)` is modular

`X₀(72)` (`Δ = ⊤`) has genus five and `96` modular automorphisms (normalizer formula with
`h = 6`).

* **Hurwitz gap** (`HurwitzGap`): `#Aut = 84 (g - 1) = 336` or `#Aut ≤ 48 (g - 1) = 192`.
* **Divisibility**: `96 ∣ #Aut`, so `#Aut ∈ {96, 192}`.
* **Excluding `192`.** Then the quotient has signature `(0; 2, 3, 8)` (`L48.no_six`). The parabolic
  element `M = (1 0; 12 1)` normalizes `Γ₀(72)` (`12 (a - d) ≡ 0 mod 72` since `a ≡ d mod 6`), its
  powers lie in `Γ₀(72)` exactly when `6 ∣ k`, and it fixes the cusp `0`. A fixed point of an
  automorphism of order six contradicts the signature.

So `#Aut(X₀(72)) = 96` and every automorphism is modular (`X0_72_full_aut`). This is one of the
`X₀(N)` cases that the paper cites from Kenku–Momose. -/

namespace Paper60.X0Aut

open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup NormalizerLean
open NormalizerLean.IndexComputation
open TauCeti.RiemannSurface MeromorphicFunction
open scoped MatrixGroups OnePoint UpperHalfPlane Manifold

/-- The modular count of `X₀(N)` from the normalizer formula, for `Δ = ⊤`. -/
theorem card_modular_top (N : ℕ) [NeZero N] (hN : 1 < N) (h index : ℕ)
    (hmax : Nat.findGreatest (admissible N (unitResidues N)) N = h)
    (hstable : ∀ Q ∈ exactDivisors (N / h ^ 2), fixesOrInverts (N / h) (unitResidues N) Q)
    (hformula : (1 : ℚ) * (psi N / psi (N / h ^ 2)) * (exactDivisors (N / h ^ 2)).card = index) :
    Nat.card {u : Analytic.Aut (gammaDelta N ⊤) // Analytic.IsModular u} = index := by
  have coverage : ∀ u : (ZMod N)ˣ, u ∈ (⊤ : Subgroup (ZMod N)ˣ) ↔ residue u ∈ unitResidues N := by
    intro u
    simp only [Subgroup.mem_top, true_iff, residue, unitResidues, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩
  have hpos : 0 < (unitResidues N).card := by
    apply Finset.card_pos.mpr
    exact ⟨1, by simp [unitResidues, hN]⟩
  have hi : (unitResidues N).card / ((unitResidues N).filter (· ∈ unitResidues N)).card = 1 := by
    rw [Finset.filter_true_of_mem (fun _ h ↦ h), Nat.div_self hpos]
  have hc := (indices_of_checks (⊤ : Subgroup (ZMod N)ˣ) (unitResidues N) h 1 index coverage hmax
    hi hstable hformula).2.2
  rw [Analytic.card_modularAut_eq_real_normalizer_relIndex _ _ (Subgroup.mem_top _),
    gammaDeltaReal_eq_normalizerLean]
  exact hc

namespace L72

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 72 ⊤

theorem mem_H_iff (g : SL(2, ℤ)) : g ∈ H ↔ ((g 1 0 : ℤ) : ZMod 72) = 0 := by
  rw [H, gammaDelta_top, Gamma0_mem]

theorem center_le_H : Subgroup.center SL(2, ℤ) ≤ H :=
  center_le_iff_neg_one_mem.mpr ((neg_one_mem_gammaDelta_iff 72 ⊤).mpr (Subgroup.mem_top _))

theorem H_withCenter : H.withCenter = H :=
  Subgroup.withCenter_eq_self_iff.mpr center_le_H

private theorem residues_of_mem {g : SL(2, ℤ)} (hg : g ∈ H) :
    (((g 0 0 + g 1 1 : ℤ) : ZMod 72) - ((g 1 1 : ℤ) : ZMod 72)) * ((g 1 1 : ℤ) : ZMod 72) = 1 := by
  have h1 := (mem_H_iff g).mp hg
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 72) hdetZ
  push_cast at hdet ⊢
  rw [h1, mul_zero, sub_zero] at hdet
  rw [add_sub_cancel_right]
  exact hdet

theorem ellipticTwo :
    Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 2} = 0 := by
  apply H.card_orderTwoElliptic_map_eq_zero
  intro γ h
  have h2 := residues_of_mem h
  rw [L72.trace_conj] at h2
  have hS : (ModularGroup.S 0 0 + ModularGroup.S 1 1 : ℤ) = 0 := by
    simp [ModularGroup.coe_S]
  rw [hS] at h2
  push_cast at h2
  have check : ∀ d : ZMod 72, (0 - d) * d = 1 → False := by decide +kernel
  exact check _ h2

theorem ellipticThree :
    Nat.card {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = 3} = 0 := by
  apply H.card_orderThreeElliptic_map_eq_zero
  intro γ h
  have h2 := residues_of_mem h
  rw [L72.trace_conj] at h2
  have hS : ((ModularGroup.T⁻¹ * ModularGroup.S) 0 0 +
      (ModularGroup.T⁻¹ * ModularGroup.S) 1 1 : ℤ) = -1 := by
    simp only [coe_mul, ModularGroup.coe_T_inv, ModularGroup.coe_S]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hS] at h2
  push_cast at h2
  have check : ∀ d : ZMod 72, (-1 - d) * d = 1 → False := by decide +kernel
  exact check _ h2

/-- **`X₀(72)` has genus five.** -/
theorem genus_H : Analytic.genus H = 5 := by
  have heq := H.twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [ellipticTwo, ellipticThree, H_withCenter] at heq
  change 12 * Analytic.genus H + 3 * 0 + 4 * 0 +
    6 * Nat.card (H.map sl2zToPSL2R).CuspOrbit = 12 + H.index at heq
  have hcusp : Nat.card (H.map sl2zToPSL2R).CuspOrbit = 16 := by
    rw [H, gammaDelta_top]
    exact L72.gamma0_cusps
  have hidx : H.index = 144 := by
    rw [H, gammaDelta_top]
    exact L72.gamma0_index
  rw [hcusp, hidx] at heq
  generalize Analytic.genus H = g at heq ⊢
  omega

/-- **`X₀(72)` has `96` modular automorphisms.** -/
theorem modular_card : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 96 :=
  card_modular_top 72 (by norm_num) 6 96 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

/-! ### The order-six automorphism fixing the cusp `0` -/

theorem conj_mem {h : SL(2, ℤ)} (hh : h ∈ H) :
    L72.Mmat * h * L72.Mmat⁻¹ ∈ H ∧ L72.Mmat⁻¹ * h * L72.Mmat ∈ H := by
  have h0 := (mem_H_iff h).mp hh
  have hdetZ : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two] at this
  have hdet := congrArg (Int.cast : ℤ → ZMod 72) hdetZ
  push_cast at hdet
  have had : ((h 0 0 : ℤ) : ZMod 72) * ((h 1 1 : ℤ) : ZMod 72) = 1 := by
    linear_combination hdet + ((h 0 1 : ℤ) : ZMod 72) * h0
  have check1 : ∀ a d : ZMod 72, a * d = 1 → 12 * a - 12 * d = 0 := by
    decide +kernel
  have h144 : (144 : ZMod 72) = 0 := by decide
  have e1 := check1 _ _ had
  constructor
  · rw [mem_H_iff, L72.conj10]
    push_cast
    linear_combination e1 + h0 - ((h 0 1 : ℤ) : ZMod 72) * h144
  · rw [mem_H_iff, L72.conj10']
    push_cast
    linear_combination -e1 + h0 - ((h 0 1 : ℤ) : ZMod 72) * h144

theorem Mmat_mem_normalizer : L72.Mmat ∈ Subgroup.normalizer (H : Set SL(2, ℤ)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ (conj_mem hh).1, fun hh ↦ ?_⟩
  have := (conj_mem hh).2
  simpa [mul_assoc] using this

theorem piM_mem : sl2zToPSL2R L72.Mmat ∈
    Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  Subgroup.le_normalizer_map sl2zToPSL2R (Subgroup.mem_map_of_mem _ Mmat_mem_normalizer)

abbrev gM : Subgroup.normalizer (Analytic.projectiveGroup H : Set PSL(2, ℝ)) :=
  ⟨sl2zToPSL2R L72.Mmat, piM_mem⟩

/-- The modular automorphism induced by `M`. -/
noncomputable def tAut : Analytic.Aut H := Analytic.normalizerAut gM

theorem mem_of_map_mem {g : SL(2, ℤ)} (h : sl2zToPSL2R g ∈ H.map sl2zToPSL2R) : g ∈ H := by
  obtain ⟨k, hk, he⟩ := Subgroup.mem_map.mp h
  have hker : k⁻¹ * g ∈ sl2zToPSL2R.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  rw [sl2zToPSL2R_ker] at hker
  have := H.mul_mem hk (center_le_H hker)
  simpa using this

theorem tAut_pow_eq_one_iff (k : ℕ) : tAut ^ k = 1 ↔ L72.Mmat ^ k ∈ H := by
  rw [tAut, ← L36.normalizerAut_pow, ← L36.normalizerAut_one,
    Analytic.normalizerAut_eq_iff, QuotientGroup.mk_one, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, Subgroup.coe_pow]
  change sl2zToPSL2R L72.Mmat ^ k ∈ H.map sl2zToPSL2R ↔ _
  rw [← map_pow]
  exact ⟨mem_of_map_mem, Subgroup.mem_map_of_mem _⟩

/-- **`M` has order six modulo `Γ₀(72)`.** -/
theorem orderOf_tAut : orderOf tAut = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨(tAut_pow_eq_one_iff 6).mpr ((mem_H_iff _).mpr ?_), ?_⟩
  · rw [L72.Mmat_pow_10]
    decide
  · intro m hm hm0
    rw [Ne, tAut_pow_eq_one_iff, mem_H_iff, L72.Mmat_pow_10]
    interval_cases m <;> decide

/-- The cusp `0` of `X₀(72)`. -/
noncomputable abbrev x0 : Analytic.Curve H :=
  Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z L72.gam0)

/-- **`M` fixes the cusp `0`.** -/
theorem tAut_x0 : tAut x0 = x0 := by
  change Subgroup.compactifiedQuotientConj _
    (Subgroup.CompactifiedQuotient.ofCusp (H.cuspOrbitOfSL2Z L72.gam0)) = _
  rw [Subgroup.compactifiedQuotientConj_ofCusp]
  unfold Subgroup.cuspOrbitOfSL2Z
  rw [Subgroup.cuspOrbitConjEquiv_cuspOrbitMk]
  congr 3
  change sl2zToPSL2R L72.Mmat • (sl2zToPSL2R L72.gam0 • (∞ : OnePoint ℝ)) =
    sl2zToPSL2R L72.gam0 • ∞
  rw [smul_smul, ← map_mul, L72.Mmat_gam0, map_mul, mul_smul, L72.Tm12_smul_infty]

/-! ### The classification -/

abbrev X := Analytic.Curve H

noncomputable instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

abbrev KX := MeromorphicFunction X

theorem k_genus : TauCeti.genus ℂ KX = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans genus_H)

instance finiteFieldAut : Finite (KX ≃ₐ[ℂ] KX) :=
  finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [k_genus]; decide)

instance finiteAut : Finite (Analytic.Aut H) :=
  Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := X) (Y := X)).injective

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H) = Nat.card (KX ≃ₐ[ℂ] KX) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X) (Y := X))

theorem dvd_card_aut : 96 ∣ Nat.card (Analytic.Aut H) := by
  have h := (Analytic.modularAutSubgroup H).card_subgroup_dvd_card
  change Nat.card {u : Analytic.Aut H // Analytic.IsModular u} ∣ Nat.card (Analytic.Aut H) at h
  rwa [modular_card] at h

/-- **`X₀(72)` does not have `192` automorphisms.** -/
theorem card_aut_ne_192 : Nat.card (Analytic.Aut H) ≠ 192 := by
  intro h192
  obtain ⟨γ, e, he, hmem, hkey⟩ := PlaceStab.exists_branch_data (X := X) ⊤
  have hc : Nat.card (⊤ : Subgroup (KX ≃ₐ[ℂ] KX)) = 192 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, ← card_aut_eq_card_fieldAut, h192]
  rw [hc] at he hkey
  rw [k_genus] at hkey
  have hno := L48.no_six γ e he (by push_cast at hkey; linarith)
  have hd := PlaceStab.dvd_ramificationIdx_of_fixed tAut x0 tAut_x0
  rw [orderOf_tAut] at hd
  have hpos : 0 < Place.ramificationIdx
      (IntermediateField.fixedField (⊤ : Subgroup (KX ≃ₐ[ℂ] KX))) (place x0) := by
    rw [← PlaceStab.card_stabilizer_eq_ramificationIdx]
    exact Nat.card_pos
  have h6 := Nat.le_of_dvd hpos hd
  exact hno _ (hmem _ (lt_of_lt_of_le (by norm_num : 1 < 6) h6)) hd

/-- **`#Aut(X₀(72)) = 96`.** -/
theorem card_aut : Nat.card (Analytic.Aut H) = 96 := by
  have hgap := HurwitzGap.card_algEquiv_eq_or_le_of_charZero (F := KX)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [k_genus]; decide)
  rw [← card_aut_eq_card_fieldAut, k_genus] at hgap
  have hge : 96 ≤ Nat.card (Analytic.Aut H) := by
    rw [← modular_card]
    exact Finite.card_subtype_le _
  have hne := card_aut_ne_192
  obtain ⟨m, hm⟩ := dvd_card_aut
  omega

end L72

/-- **`X₀(72)` has genus five and exactly `96` automorphisms, all of them modular.** -/
theorem X0_72_full_aut :
    Analytic.genus (gammaDelta 72 ⊤) = 5 ∧ Nat.card (Analytic.Aut (gammaDelta 72 ⊤)) = 96 ∧
      ∀ u : Analytic.Aut (gammaDelta 72 ⊤), Analytic.IsModular u := by
  refine ⟨L72.genus_H, L72.card_aut, fun u ↦ ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut L72.H // Analytic.IsModular u} <
      Nat.card (Analytic.Aut L72.H) := Finite.card_subtype_lt hu
  rw [L72.modular_card, L72.card_aut] at hlt
  omega

end Paper60.X0Aut

#print axioms Paper60.X0Aut.card_modular_top
#print axioms Paper60.X0Aut.L72.genus_H
#print axioms Paper60.X0Aut.L72.modular_card
#print axioms Paper60.X0Aut.X0_72_full_aut
