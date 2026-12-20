import Paper60.OpusBases.T1R32.Eis
import Paper60.OpusBases.T1R32.Samples
import Paper60.OpusBases.X69.Forms
import Paper60.OpusFour.Row32.Cover
import Paper60.IndependentWork.HeckeInclusion.Result
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # Thirteen weight-two cusp forms on Γ_Δ(69), Table 1 row 32

Zero-based Table 1 row 32 is X = X_Δ(69), Δ = ⟨−1, 44⟩ (index two in (ℤ/69)ˣ), of genus 13
(`X0Batch.Cover69.genus_H`). `SX` is the space of weight-two cusp forms on Γ_Δ(69) and
`delta` = ⟨2⟩ = `diamondH … Row32.d2` is the relative diamond operator on it (`diamondH` of
`IndependentWork.HeckeInclusion`, the restriction of Tau Ceti's diamond operator on S₂(Γ₁(69))).
The characters of (ℤ/69)ˣ trivial on Δ are 1 and χ₆₉ = (−23/·)(−3/·), and χ₆₉(2) = −1.

* **Plus family.** `plusPiece j` is the restriction to Γ_Δ(69) of the coordinates `X69.y j` of
  S₂(Γ₀(69)) (`OpusBases.X69.Forms`; `y₀` = 69a). Every diamond fixes them, since they are
  Γ₀(69)-invariant (`diamondH_plusPiece`). Their coefficients are the table `X69.jy`.
* **Minus family.** `prodX i t = W·F` with `W ∈ {W₁ = η(τ)η(23τ), W₃ = η(3τ)η(69τ)}` (weight one,
  nebentypus (−23/·), `X69.W`) and `F ∈ {F₁, F₂₃}` (weight one, nebentypus (−3/·), `T1R32.F`).
  The product transforms under Γ₀(69) by χ₆₉(d), which is 1 on Γ_Δ(69) (`chi69Z_of_mem`), and
  vanishes at every cusp because W does. So δ acts by χ₆₉(2) = −1 (`delta_prodX`). The minus
  family `minusPiece` consists of the four products and U₃(W₁F₁), U₃(W₁F₂₃), where U₃ is Tau
  Ceti's T₃ (`heckeH … 3`); it commutes with δ, and aₙ(U₃f) = a₃ₙ(f) (`coeffX_U3X`). -/

namespace Paper60.OpusBases.T1R32

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane Paper60.IndependentWork.HeckeInclusion HeckeRing.GL2
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section

abbrev Da : Subgroup (ZMod 69)ˣ := X0Batch.Cover69.Da

theorem gamma1_le_r32 : Gamma1 69 ≤ gammaDelta 69 Da := gamma1_le_gammaDelta 69 Da
theorem r32_le_gamma0 : gammaDelta 69 Da ≤ Gamma0 69 := gammaDelta_le_gamma0 69 Da

theorem r32_le_top : gammaDelta 69 Da ≤ gammaDelta 69 ⊤ :=
  Subgroup.map_mono (Subgroup.comap_mono le_top)

/-- Weight-two cusp forms on X_Δ(69). -/
abbrev SX := SH (gammaDelta 69 Da)

/-- The relative diamond δ = ⟨2⟩ on S₂(Γ_Δ(69)). -/
def delta : Module.End ℂ SX := diamondH gamma1_le_r32 r32_le_gamma0 OpusFour.Row32.d2

/-- U₃ = T₃ on S₂(Γ_Δ(69)) (3 divides the level). -/
def U3X : Module.End ℂ SX := heckeH gamma1_le_r32 r32_le_gamma0 3

/-! ### Coefficients -/

/-- The coefficient of q^m, as a linear functional on S₂(Γ_Δ(69)). -/
def coeffX (m : ℕ) : SX →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff m).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 69) (2 : ℤ)).comp
      (CuspForm.toModularFormₗ.comp (resH gamma1_le_r32)))

theorem coeffX_apply (m : ℕ) (f : SX) :
    coeffX m f = (qExpansion 1 (f : ℍ → ℂ)).coeff m := rfl

theorem coeffX_heckeH (q : ℕ) [NeZero q] (hq : q.Prime) (f : SX) (m : ℕ) :
    coeffX m (heckeH gamma1_le_r32 r32_le_gamma0 q f) = coeffX (q * m) f +
      if q ∣ m then (q : ℂ) * (qExpansion 1
        (diamondOpCuspNat 2 q (resH gamma1_le_r32 f) : ℍ → ℂ)).coeff (m / q) else 0 := by
  rw [coeffX_apply, coeffX_apply]
  change (qExpansion 1 (resH gamma1_le_r32 (heckeH gamma1_le_r32 r32_le_gamma0 q f) :
    ℍ → ℂ)).coeff m = (qExpansion 1 (resH gamma1_le_r32 f : ℍ → ℂ)).coeff (q * m) + _
  rw [resH_heckeH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hq
    (resH gamma1_le_r32 f) m
  norm_num [heckeTCuspNat] at he ⊢
  exact he

/-- **aₙ(U₃f) = a₃ₙ(f)**: the diamond ⟨3⟩ vanishes since 3 divides 69. -/
theorem coeffX_U3X (f : SX) (m : ℕ) : coeffX m (U3X f) = coeffX (3 * m) f := by
  rw [U3X, coeffX_heckeH 3 (by norm_num),
    diamondOpCuspNat_of_not_coprime (N := 69) 2 (by decide : ¬ Nat.Coprime 3 69)]
  simp [qExpansion_zero]

/-- Diamond operators commute with the Hecke operators on S₂(Γ_Δ(69)). -/
theorem diamondH_heckeH (e : (ZMod 69)ˣ) (q : ℕ) [NeZero q] (f : SX) :
    diamondH gamma1_le_r32 r32_le_gamma0 e (heckeH gamma1_le_r32 r32_le_gamma0 q f) =
      heckeH gamma1_le_r32 r32_le_gamma0 q (diamondH gamma1_le_r32 r32_le_gamma0 e f) := by
  apply resH_injective gamma1_le_r32
  rw [resH_diamondH, resH_heckeH, resH_heckeH, resH_diamondH]
  exact (LinearMap.congr_fun (commute_heckeTCuspNat_diamondOpCusp 2 q e).eq _).symm

/-! ### The character χ₆₉ -/

theorem chi69Z_of_mem : ∀ x ∈ X0Batch.Cover69.S, chi69Z x = 1 := by decide +kernel

theorem chi69Z_two : chi69Z ((2 : ℕ) : ZMod 69) = -1 := by decide +kernel

theorem isS3_F (t : ℕ) (ht : t = 1 ∨ t = 23) :
    ∀ γ ∈ X69.H, ⇑(F t ht) ∣[(1 : ℤ)] γ = sgn3 γ • ⇑(F t ht) := fun γ hγ => by
  rw [SL_slash]
  exact slash_F t ht γ (X69.mem_gamma0 hγ)

/-- `W·F` transforms under Γ₀(69) by χ₆₉(d). -/
theorem prod_slash (i : Fin 2) (t : ℕ) (ht : t = 1 ∨ t = 23) (γ : SL(2, ℤ)) (hγ : γ ∈ X69.H) :
    (⇑(X69.W i) * ⇑(F t ht)) ∣[(1 + 1 : ℤ)] γ =
      (chi69Z ((γ 1 1 : ℤ) : ZMod 69) : ℂ) • (⇑(X69.W i) * ⇑(F t ht)) := by
  rw [mul_slash_SL2, X69.isS_W i γ hγ, isS3_F t ht γ hγ, smul_mul_smul_comm, sgn_mul_sgn3]

/-! ### The minus family -/

/-- `W·F` as a cusp form on Γ_Δ(69). -/
def prodX (i : Fin 2) (t : ℕ) (ht : t = 1 ∨ t = 23) : SX where
  toFun := (X69.W i).mul (F t ht)
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hA
    have h := prod_slash i t ht γ (r32_le_top hγ)
    rw [chi69Z_of_mem _ ((X0Batch.Cover69.mem_H_iff γ).mp hγ).2, Int.cast_one, one_smul] at h
    exact h
  holo' := ((X69.W i).mul (F t ht)).holo'
  zero_at_cusps' hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
    intro γ _
    change IsZeroAtImInfty ((X69.wFun i * ⇑(F t ht)) ∣[(1 + 1 : ℤ)] γ)
    rw [mul_slash_SL2]
    exact (X69.zero_W i γ).mul_boundedAtFilter (ModularFormClass.bdd_at_infty_slash (F t ht) γ)

theorem coe_prodX (i : Fin 2) (t : ℕ) (ht : t = 1 ∨ t = 23) :
    ⇑(prodX i t ht) = ⇑((X69.W i).mul (F t ht)) := rfl

/-- **The diamond δ = ⟨2⟩ acts on the products by χ₆₉(2) = −1.** -/
theorem delta_prodX (i : Fin 2) (t : ℕ) (ht : t = 1 ∨ t = 23) :
    delta (prodX i t ht) = (-1 : ℂ) • prodX i t ht := by
  apply resH_injective gamma1_le_r32
  rw [delta, resH_diamondH, map_smul]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective (N := 69) OpusFour.Row32.d2
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 _ b hb, FunLike.coe_smul, coe_resH]
  have hbH : (b : SL(2, ℤ)) ∈ X69.H := by
    rw [X69.full_level]
    exact b.2
  have hd : ((((b : SL(2, ℤ)) 1 1 : ℤ)) : ZMod 69) = ((2 : ℕ) : ZMod 69) := by
    have e : (((Gamma0Map 69).toHomUnits b : (ZMod 69)ˣ) : ZMod 69) =
        (((b : SL(2, ℤ)) 1 1 : ℤ) : ZMod 69) := rfl
    rw [← e, hb, OpusFour.Row32.d2, ZMod.coe_unitOfCoprime]
  have h := prod_slash i t ht b hbH
  rw [hd, chi69Z_two] at h
  change (⇑(X69.W i) * ⇑(F t ht)) ∣[(1 + 1 : ℤ)] (b : SL(2, ℤ)) = _ at h
  rw [SL_slash] at h
  rw [coe_prodX, show (2 : ℤ) = 1 + 1 by norm_num]
  exact h.trans (by push_cast; rfl)

/-- The four products `W₁F₁, W₁F₂₃, W₃F₁, W₃F₂₃`. -/
def prodPiece : Fin 4 → SX :=
  ![prodX 0 1 (Or.inl rfl), prodX 0 23 (Or.inr rfl), prodX 1 1 (Or.inl rfl),
    prodX 1 23 (Or.inr rfl)]

theorem delta_prodPiece (k : Fin 4) : delta (prodPiece k) = (-1 : ℂ) • prodPiece k := by
  fin_cases k <;> exact delta_prodX _ _ _

/-- **The minus family**: the four products, U₃(W₁F₁) and U₃(W₁F₂₃). -/
def minusPiece : Fin 6 → SX :=
  ![prodPiece 0, prodPiece 1, prodPiece 2, prodPiece 3, U3X (prodPiece 0), U3X (prodPiece 1)]

/-- **The diamond δ = ⟨2⟩ acts on the minus family by −1.** -/
theorem delta_minusPiece (i : Fin 6) : delta (minusPiece i) = (-1 : ℂ) • minusPiece i := by
  have hU (k : Fin 4) : delta (U3X (prodPiece k)) = (-1 : ℂ) • U3X (prodPiece k) := by
    rw [delta, U3X, diamondH_heckeH, ← delta, delta_prodPiece, map_smul]
  fin_cases i
  · exact delta_prodPiece 0
  · exact delta_prodPiece 1
  · exact delta_prodPiece 2
  · exact delta_prodPiece 3
  · exact hU 0
  · exact hU 1

/-! ### Coefficient tables of the minus family -/

theorem tab_F1 : X69.Tab (F 1 (Or.inl rfl)) jF1 := fun n hn ↦
  (coeff_F 1 _ n).trans (by rw [jF1_check n hn])

theorem tab_F23 : X69.Tab (F 23 (Or.inr rfl)) jF23 := fun n hn ↦
  (coeff_F 23 _ n).trans (by rw [jF23_check n hn])

/-- The tables `jQ0 … jQ3` of the four products. -/
def jQ : Fin 4 → ℕ → ℤ := ![jQ0, jQ1, jQ2, jQ3]

theorem coeffX_prodPiece (k : Fin 4) (n : ℕ) (hn : n < 301) :
    coeffX n (prodPiece k) = (jQ k n : ℂ) := by
  rw [coeffX_apply]
  fin_cases k
  · exact X69.tab_mulG1 X69.tab_W0 tab_F1 jQ0_check n hn
  · exact X69.tab_mulG1 X69.tab_W0 tab_F23 jQ1_check n hn
  · exact X69.tab_mulG1 X69.tab_W1 tab_F1 jQ2_check n hn
  · exact X69.tab_mulG1 X69.tab_W1 tab_F23 jQ3_check n hn

/-- The coefficients of the minus family through q¹⁰⁰ are `Minus.jet`. -/
theorem coeffX_minusPiece (i : Fin 6) (n : ℕ) (hn : n ≤ 100) :
    coeffX n (minusPiece i) = (Minus.jet i n : ℂ) := by
  fin_cases i
  · exact coeffX_prodPiece 0 n (by omega)
  · exact coeffX_prodPiece 1 n (by omega)
  · exact coeffX_prodPiece 2 n (by omega)
  · exact coeffX_prodPiece 3 n (by omega)
  · exact (coeffX_U3X _ n).trans (coeffX_prodPiece 0 (3 * n) (by omega))
  · exact (coeffX_U3X _ n).trans (coeffX_prodPiece 1 (3 * n) (by omega))

/-- `W₁F₁ = q + 5q² − 7q³ + ⋯` is not zero. -/
theorem minusPiece_ne_zero : minusPiece 0 ≠ 0 := by
  intro h
  have h1 := coeffX_minusPiece 0 1 (by norm_num)
  have h2 : Minus.jet 0 1 = 1 := by decide +kernel
  rw [h, map_zero, h2] at h1
  norm_num at h1

/-! ### The plus family: S₂(Γ₀(69)) -/

/-- The coordinates `X69.y` of S₂(Γ₀(69)), restricted to Γ_Δ(69). -/
def plusPiece (j : Fin 7) : SX :=
  CuspForm.restrict (Subgroup.map_mono r32_le_top) (X69.y j)

theorem coe_plusPiece (j : Fin 7) : ⇑(plusPiece j) = ⇑(X69.y j) := rfl

/-- The coefficients of the plus forms through q³⁰⁰ are the table `X69.jy`. -/
theorem coeffX_plusPiece (j : Fin 7) (n : ℕ) (hn : n < 301) :
    coeffX n (plusPiece j) = (X69.jy j n : ℂ) :=
  X69.tab_y j n hn

/-- **Every diamond fixes the plus forms**, which are Γ₀(69)-invariant. -/
theorem diamondH_plusPiece (e : (ZMod 69)ˣ) (j : Fin 7) :
    diamondH gamma1_le_r32 r32_le_gamma0 e (plusPiece j) = plusPiece j := by
  apply resH_injective gamma1_le_r32
  rw [resH_diamondH]
  obtain ⟨b, hb⟩ := Gamma0Map_toHomUnits_surjective e
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 e b hb, coe_resH, coe_plusPiece]
  have hbH : (b : SL(2, ℤ)) ∈ gammaDelta 69 ⊤ :=
    Subgroup.mem_map_of_mem _
      (show b ∈ (⊤ : Subgroup (ZMod 69)ˣ).comap (gamma0UnitMap 69) from Subgroup.mem_top _)
  exact (X69.y j).slash_action_eq' _ (Subgroup.mem_map_of_mem _ hbH)

/-- **The diamond δ = ⟨2⟩ acts on the plus forms by 1.** -/
theorem delta_plusPiece (j : Fin 7) : delta (plusPiece j) = (1 : ℂ) • plusPiece j := by
  rw [delta, diamondH_plusPiece, one_smul]

end

end Paper60.OpusBases.T1R32

#print axioms Paper60.OpusBases.T1R32.delta_minusPiece
#print axioms Paper60.OpusBases.T1R32.delta_plusPiece
#print axioms Paper60.OpusBases.T1R32.coeffX_minusPiece
#print axioms Paper60.OpusBases.T1R32.coeffX_plusPiece
