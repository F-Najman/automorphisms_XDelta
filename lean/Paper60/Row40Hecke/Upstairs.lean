import Paper60.Row40Hecke.Hecke7
import Paper60.Row40Hecke.Cover

/-! # The genus-nine curve of row 16: pullback, the diamond δ = ⟨9⟩ and the identity for B

`SX` is the space of weight-two cusp forms on Γ_Δ(40), Δ = ⟨−1, 21⟩ (Table 1, zero-based row 16),
with the genuine operators `T7X`, `E7X`, `BX` = ⟨7⟩⁻¹T₇² and `delta` = ⟨9⟩ from
`IndependentWork.HeckeInclusion`.

* δ² = 1, and its +1 eigenspace is exactly the pullback of S₂(Γ_Δ′(40)) from the genus-five curve Y.
* The pullback intertwines T₇, ⟨7⟩ and B. On the +1 eigenspace (B − 4)(B − 16) = 0.
* `identity_of_minus`: if T₇ vanishes on the −1 eigenspace of δ, then
  32(I − δ) = (B − 4I)(B − 16I) on all of S₂(Γ_Δ(40)). `identity_iff` gives the exact
  equivalent condition B(B − 20) = 0 on the −1 eigenspace.

The vanishing of T₇ on the −1 eigenspace is not proved here. -/

namespace Paper60.Row40Hecke

open Paper60.Row40 Paper60.IndependentWork.HeckeInclusion CongruenceSubgroup
  Matrix.SpecialLinearGroup UpperHalfPlane TauCeti HeckeRing.GL2 Polynomial
open Paper60.ClaudeWork.DescentModular (gammaDelta_mono)
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

theorem gamma1_le_row16 : Gamma1 40 ≤ gammaDelta 40 Da := gamma1_le_gammaDelta 40 Da
theorem row16_le_gamma0 : gammaDelta 40 Da ≤ Gamma0 40 := gammaDelta_le_gamma0 40 Da
private theorem coprime9 : Nat.Coprime 9 40 := by decide

/-- Weight-two cusp forms on the genus-nine curve of row 16. -/
abbrev SX := SH (gammaDelta 40 Da)

/-- The relative diamond class of 9 modulo 40. -/
def d9 : (ZMod 40)ˣ := ZMod.unitOfCoprime 9 coprime9

/-- T₇ on S₂(Γ_Δ(40)). -/
def T7X : Module.End ℂ SX := heckeH gamma1_le_row16 row16_le_gamma0 7

/-- ⟨7⟩ on S₂(Γ_Δ(40)). -/
def E7X : Module.End ℂ SX := diamondH gamma1_le_row16 row16_le_gamma0 d7

/-- B = ⟨7⟩⁻¹T₇² on S₂(Γ_Δ(40)). -/
def BX : Module.End ℂ SX := sumSqOp gamma1_le_row16 row16_le_gamma0 7 (by decide)

/-- The relative diamond δ = ⟨9⟩ on S₂(Γ_Δ(40)). -/
def delta : Module.End ℂ SX := diamondH gamma1_le_row16 row16_le_gamma0 d9

theorem BX_eq : BX = diamondH gamma1_le_row16 row16_le_gamma0 d7⁻¹ * T7X * T7X := rfl

/-! ### δ is an involution -/

theorem d9_mul_self : d9 * d9 = 1 := Units.ext (by decide)

theorem delta_delta (f : SX) : delta (delta f) = f := by
  apply resH_injective gamma1_le_row16
  rw [delta, resH_diamondH, resH_diamondH, ← LinearMap.comp_apply, ← diamondOpCusp_mul,
    d9_mul_self, diamondOpCusp_one, LinearMap.id_apply]

theorem delta_sq : delta * delta = 1 := LinearMap.ext delta_delta

/-! ### Pullback from Y -/

/-- Pullback of cusp forms from Y (row 17) to X (row 16). -/
def pullbackY : S40 →ₗ[ℂ] SX where
  toFun := CuspForm.restrict (Subgroup.map_mono (gammaDelta_mono Da_le_Db))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coe_pullbackY (g : S40) : (pullbackY g : ℍ → ℂ) = g :=
  CuspForm.coe_restrict (Subgroup.map_mono (gammaDelta_mono Da_le_Db)) g

theorem pullbackY_injective : Function.Injective pullbackY := by
  intro f g h
  apply DFunLike.coe_injective
  rw [← coe_pullbackY f, ← coe_pullbackY g, h]

private theorem resH_pullbackY (g : S40) :
    resH gamma1_le_row16 (pullbackY g) = resH gamma1_le_row17 g := by
  apply DFunLike.coe_injective
  rw [coe_resH, coe_resH, coe_pullbackY]

theorem pullbackY_T7 (g : S40) : pullbackY (T7 g) = T7X (pullbackY g) := by
  apply resH_injective gamma1_le_row16
  rw [resH_pullbackY, T7X, resH_heckeH, resH_pullbackY, T7, resH_heckeH]

theorem pullbackY_diamond (d : (ZMod 40)ˣ) (g : S40) :
    pullbackY (diamondH gamma1_le_row17 row17_le_gamma0 d g) =
      diamondH gamma1_le_row16 row16_le_gamma0 d (pullbackY g) := by
  apply resH_injective gamma1_le_row16
  rw [resH_pullbackY, resH_diamondH, resH_diamondH, resH_pullbackY]

theorem pullbackY_E7 (g : S40) : pullbackY (E7 g) = E7X (pullbackY g) :=
  pullbackY_diamond d7 g

theorem pullbackY_B (g : S40) : pullbackY (B g) = BX (pullbackY g) := by
  change pullbackY (diamondH gamma1_le_row17 row17_le_gamma0 d7⁻¹ (T7 (T7 g))) =
    diamondH gamma1_le_row16 row16_le_gamma0 d7⁻¹ (T7X (T7X (pullbackY g)))
  rw [pullbackY_diamond, pullbackY_T7, pullbackY_T7]

/-- An element of Γ_Δ′(40) with lower-right entry 9. -/
def gamma9 : SL(2, ℤ) := ⟨!![9, 2; 40, 9], by norm_num [Matrix.det_fin_two_of]⟩

theorem gamma9_mem_gamma0 : gamma9 ∈ Gamma0 40 := by
  rw [Gamma0_mem]
  decide

theorem d9_mem_Db : d9 ∈ Db :=
  NearHurwitzWork.L40b.mem_D40b_iff.mpr (by decide)

theorem gamma9_unit : (Gamma0Map 40).toHomUnits ⟨gamma9, gamma9_mem_gamma0⟩ = d9 :=
  Units.ext (by decide)

theorem gamma9_mem : gamma9 ∈ gammaDelta 40 Db :=
  Subgroup.mem_map.mpr ⟨⟨gamma9, gamma9_mem_gamma0⟩,
    show gamma0UnitMap 40 _ ∈ Db from gamma9_unit ▸ d9_mem_Db, rfl⟩

/-- The relative diamond 9 lies in Δ′, so δ fixes every pulled-back form. -/
theorem delta_pullbackY (g : S40) : delta (pullbackY g) = pullbackY g := by
  rw [delta, ← pullbackY_diamond]
  congr 1
  apply resH_injective gamma1_le_row17
  rw [resH_diamondH]
  have h := (mem_range_resH_iff gamma1_le_row17 row17_le_gamma0 (resH gamma1_le_row17 g)).mp
    ⟨g, rfl⟩ ⟨gamma9, gamma9_mem_gamma0⟩ gamma9_mem
  rwa [gamma9_unit] at h

/-- Diamonds with class in Δ fix the Γ₁ restriction of a form on X. -/
private theorem fixed_of_mem_Da (f : SX) {u : (ZMod 40)ˣ} (hu : u ∈ Da) :
    diamondOpCusp 2 u (resH gamma1_le_row16 f) = resH gamma1_le_row16 f := by
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective u
  have hmem : (b : SL(2, ℤ)) ∈ gammaDelta 40 Da :=
    Subgroup.mem_map.mpr ⟨b, show gamma0UnitMap 40 b ∈ Da from hb ▸ hu, rfl⟩
  have h := (mem_range_resH_iff gamma1_le_row16 row16_le_gamma0 (resH gamma1_le_row16 f)).mp
    ⟨f, rfl⟩ b hmem
  rwa [hb] at h

private theorem coset_Da : ∀ x : ZMod 40, x ∈ NearHurwitzWork.L40b.S40b →
    x ∉ NearHurwitzWork.L40a.S40a → x * 9 ∈ NearHurwitzWork.L40a.S40a := by
  decide

/-- **The +1 eigenspace of δ is the pullback from Y.** -/
theorem delta_eq_self_iff (f : SX) : delta f = f ↔ f ∈ LinearMap.range pullbackY := by
  constructor
  · intro hf
    have hfix : ∀ b : Gamma0 40, (b : SL(2, ℤ)) ∈ gammaDelta 40 Db →
        diamondOpCusp 2 ((Gamma0Map 40).toHomUnits b) (resH gamma1_le_row16 f) =
          resH gamma1_le_row16 f := by
      intro b hb
      obtain ⟨x, hx, hxb⟩ := Subgroup.mem_map.mp hb
      have hxb' : x = b := Subtype.ext hxb
      subst hxb'
      have hu : (Gamma0Map 40).toHomUnits x ∈ Db := hx
      by_cases ha : (Gamma0Map 40).toHomUnits x ∈ Da
      · exact fixed_of_mem_Da f ha
      · have h9 : (Gamma0Map 40).toHomUnits x * d9 ∈ Da := by
          apply NearHurwitzWork.L40a.mem_D40a_iff.mpr
          rw [Units.val_mul]
          exact coset_Da _ (NearHurwitzWork.L40b.mem_D40b_iff.mp hu)
            (fun h ↦ ha (NearHurwitzWork.L40a.mem_D40a_iff.mpr h))
        have hd : resH gamma1_le_row16 (delta f) = diamondOpCusp 2 d9 (resH gamma1_le_row16 f) :=
          resH_diamondH _ _ _ _
        rw [hf] at hd
        calc diamondOpCusp 2 ((Gamma0Map 40).toHomUnits x) (resH gamma1_le_row16 f)
            = diamondOpCusp 2 ((Gamma0Map 40).toHomUnits x * d9 * d9)
                (resH gamma1_le_row16 f) := by
              rw [mul_assoc, d9_mul_self, mul_one]
          _ = diamondOpCusp 2 ((Gamma0Map 40).toHomUnits x * d9)
                (diamondOpCusp 2 d9 (resH gamma1_le_row16 f)) := by
              rw [diamondOpCusp_mul, LinearMap.comp_apply]
          _ = resH gamma1_le_row16 f := by rw [← hd, fixed_of_mem_Da f h9]
    obtain ⟨g, hg⟩ := (mem_range_resH_iff gamma1_le_row17 row17_le_gamma0 _).mpr hfix
    refine ⟨g, resH_injective gamma1_le_row16 ?_⟩
    rw [resH_pullbackY]
    exact hg
  · rintro ⟨g, rfl⟩
    exact delta_pullbackY g

/-- The +1 eigenspace of δ, identified with the pullback of the cusp forms on Y. -/
theorem eigenspace_delta_one : Module.End.eigenspace delta 1 = LinearMap.range pullbackY := by
  ext f
  rw [Module.End.mem_eigenspace_iff, one_smul]
  exact delta_eq_self_iff f

/-- The pullback identifies the cusp forms on Y with the +1 eigenspace of δ. -/
def pullbackYEquiv : S40 ≃ₗ[ℂ] Module.End.eigenspace delta 1 :=
  (LinearEquiv.ofInjective pullbackY pullbackY_injective).trans
    (LinearEquiv.ofEq _ _ eigenspace_delta_one.symm)

theorem finrank_eigenspace_delta_one : Module.finrank ℂ (Module.End.eigenspace delta 1) = 5 := by
  rw [← pullbackYEquiv.finrank_eq, finrank_S40]

/-! ### The identity 32(I − δ) = (B − 4I)(B − 16I) -/

private theorem diag_quadratic :
    (Matrix.diagonal (![4, 4, 16, 4, 4] : Fin 5 → ℤ) - 4) *
      (Matrix.diagonal (![4, 4, 16, 4, 4] : Fin 5 → ℤ) - 16) = 0 := by
  have h : ∀ i j : Fin 5, ((Matrix.diagonal (![4, 4, 16, 4, 4] : Fin 5 → ℤ) - 4) *
      (Matrix.diagonal (![4, 4, 16, 4, 4] : Fin 5 → ℤ) - 16)) i j = 0 := by
    decide +kernel
  exact Matrix.ext h

/-- On Y, (B − 4)(B − 16) = 0. -/
theorem B_quadratic : (B - 4) * (B - 16) = 0 := by
  apply (LinearMap.toMatrixAlgEquiv basis40).injective
  have hB : LinearMap.toMatrixAlgEquiv basis40 B =
      (Matrix.diagonal (![4, 4, 16, 4, 4] : Fin 5 → ℤ)).map (Int.castRingHom ℂ) := toMatrix_B
  have h := congrArg (Int.castRingHom ℂ).mapMatrix diag_quadratic
  rw [map_mul, map_sub, map_sub, map_ofNat, map_ofNat, map_zero, RingHom.mapMatrix_apply] at h
  rw [map_mul, map_sub, map_sub, map_ofNat, map_ofNat, hB, map_zero, h]

private theorem pullbackY_sub_ofNat (n : ℕ) [n.AtLeastTwo] (g : S40) :
    (BX - (OfNat.ofNat n : Module.End ℂ SX)) (pullbackY g) =
      pullbackY ((B - (OfNat.ofNat n : Module.End ℂ S40)) g) := by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, pullbackY_B]
  congr 1

/-- On the +1 eigenspace of δ, (B − 4)(B − 16) = 0. -/
theorem B_quadratic_of_delta (f : SX) (hf : delta f = f) : ((BX - 4) * (BX - 16)) f = 0 := by
  obtain ⟨g, rfl⟩ := (delta_eq_self_iff f).mp hf
  change (BX - 4) ((BX - 16) (pullbackY g)) = 0
  rw [pullbackY_sub_ofNat, pullbackY_sub_ofNat]
  change pullbackY (((B - 4) * (B - 16)) g) = 0
  rw [B_quadratic, LinearMap.zero_apply, map_zero]

private theorem ofNat_apply_eq_smul (n : ℕ) [n.AtLeastTwo] (x : SX) :
    (OfNat.ofNat n : Module.End ℂ SX) x = (OfNat.ofNat n : ℂ) • x := by
  rw [Module.End.ofNat_apply, ofNat_smul_eq_nsmul (R := ℂ)]

/-- **The identity on the whole cusp space of X is equivalent to its −1 half.** Since δ is an
involution and (B − 4)(B − 16) vanishes on the +1 eigenspace, the identity
32(I − δ) = (B − 4I)(B − 16I) holds exactly when (B − 4)(B − 16) = 64 on the −1 eigenspace,
that is, when B(B − 20) = 0 there. -/
theorem identity_iff :
    (32 : ℂ) • (1 - delta) = (BX - 4) * (BX - 16) ↔
      ∀ f : SX, delta f = -f → ((BX - 4) * (BX - 16)) f = (64 : ℂ) • f := by
  have hL (x : SX) : ((32 : ℂ) • (1 - delta)) x = (32 : ℂ) • (x - delta x) := rfl
  constructor
  · intro h f hf
    rw [← h, hL, hf, sub_neg_eq_add, ← two_smul ℂ f, smul_smul]
    norm_num
  · intro hminus
    apply LinearMap.ext
    intro f
    let fp : SX := (2 : ℂ)⁻¹ • (f + delta f)
    let fm : SX := (2 : ℂ)⁻¹ • (f - delta f)
    have hf : f = fp + fm := by
      simp only [fp, fm, ← smul_add]
      rw [add_add_sub_cancel, ← two_smul ℂ f, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hp : delta fp = fp := by
      simp only [fp, map_smul, map_add, delta_delta, add_comm]
    have hm : delta fm = -fm := by
      simp only [fm, map_smul, map_sub, delta_delta, ← smul_neg, neg_sub]
    rw [hf, map_add, map_add, B_quadratic_of_delta fp hp, hminus fm hm, zero_add, hL, hL, hp, hm,
      sub_self, smul_zero, zero_add, sub_neg_eq_add, ← two_smul ℂ fm, smul_smul]
    norm_num

/-- **The identity from vanishing of T₇ on the −1 eigenspace of δ.** -/
theorem identity_of_minus (hminus : ∀ f : SX, delta f = -f → T7X f = 0) :
    (32 : ℂ) • (1 - delta) = (BX - 4) * (BX - 16) := by
  refine identity_iff.mpr fun fm hm ↦ ?_
  have hBm : BX fm = 0 := by
    change diamondH gamma1_le_row16 row16_le_gamma0 d7⁻¹ (T7X (T7X fm)) = 0
    rw [hminus fm hm, map_zero, map_zero]
  change (BX - 4) ((BX - 16) fm) = _
  rw [LinearMap.sub_apply BX 16 fm, hBm, zero_sub, map_neg, LinearMap.sub_apply,
    ofNat_apply_eq_smul 16 fm, map_smul, hBm, smul_zero, zero_sub, neg_neg,
    ofNat_apply_eq_smul 4, smul_smul]
  norm_num

end
end Paper60.Row40Hecke
