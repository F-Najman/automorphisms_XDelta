import Paper60.Row40Hecke.Basis
import Paper60.Row40Hecke.Matrix
import Paper60.IndependentWork.HeckeInclusion.Result

/-! # The genuine T₇ and ⟨7⟩ on the genus-five curve of row 17

`T7`, `E7` and `B` are `heckeH`, `diamondH` and `sumSqOp` of `IndependentWork.HeckeInclusion`
for H = Γ_Δ′(40), Δ′ = ⟨−1, 9, 21, 31⟩. They are the restrictions of Tau Ceti's operators on
S₂(Γ₁(40)), and B = ⟨7⟩⁻¹T₇².

* ⟨7⟩ acts on the basis by the signs (1, 1, 1, −1, −1), by the eta-quotient slash formula for
  (23 4; 40 7). ⟨7⟩⁻¹ acts the same way, for (7 4; 40 23).
* The coefficient formula a_m(T₇f) = a_{7m}(f) + [7 ∣ m]·7·a_{m/7}(⟨7⟩f) and the certified
  degree-49 coefficients give the coefficients of T₇ on the basis at the five pivots.
  Invertibility of the pivot matrix identifies T₇ with `t7`.
* B has matrix diag(4, 4, 16, 4, 4) and characteristic polynomial (X − 4)⁴(X − 16). -/

namespace Paper60.Row40Hecke

open Paper60.Row40 Paper60.IndependentWork.HeckeInclusion CongruenceSubgroup
  Matrix.SpecialLinearGroup UpperHalfPlane TauCeti HeckeRing.GL2 Polynomial
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

theorem gamma1_le_row17 : Gamma1 40 ≤ gammaDelta 40 D := gamma1_le_gammaDelta 40 D
theorem row17_le_gamma0 : gammaDelta 40 D ≤ Gamma0 40 := gammaDelta_le_gamma0 40 D
private theorem coprime7 : Nat.Coprime 7 40 := by decide

/-- The diamond class of 7 modulo 40. -/
def d7 : (ZMod 40)ˣ := ZMod.unitOfCoprime 7 coprime7

/-- The Hecke operator T₇ on S₂(Γ_Δ′(40)). -/
def T7 : Module.End ℂ S40 := heckeH gamma1_le_row17 row17_le_gamma0 7

/-- The diamond operator ⟨7⟩ on S₂(Γ_Δ′(40)). -/
def E7 : Module.End ℂ S40 := diamondH gamma1_le_row17 row17_le_gamma0 d7

/-- B = ⟨7⟩⁻¹T₇². -/
def B : Module.End ℂ S40 := sumSqOp gamma1_le_row17 row17_le_gamma0 7 coprime7

theorem B_eq : B = diamondH gamma1_le_row17 row17_le_gamma0 d7⁻¹ * T7 * T7 := rfl

/-! ### The coefficient formula -/

theorem coeff_T7 (f : S40) (m : ℕ) :
    coeffLM m (T7 f) = coeffLM (7 * m) f +
      if 7 ∣ m then 7 * coeffLM (m / 7) (E7 f) else 0 := by
  rw [coeffLM_apply, coeffLM_apply, coeffLM_apply]
  change (qExpansion 1 (resH gamma1_le_row17 (heckeH gamma1_le_row17 row17_le_gamma0 7 f) : ℍ → ℂ)).coeff m =
    (qExpansion 1 (resH gamma1_le_row17 f : ℍ → ℂ)).coeff (7 * m) +
      if 7 ∣ m then 7 * (qExpansion 1 (resH gamma1_le_row17 (diamondH gamma1_le_row17 row17_le_gamma0 d7 f) : ℍ → ℂ)).coeff (m / 7)
      else 0
  rw [resH_heckeH, resH_diamondH]
  have hp : Nat.Prime 7 := by norm_num
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (resH gamma1_le_row17 f) m
  rw [diamondOpCuspNat_of_coprime 2 coprime7] at he
  norm_num [heckeTCuspNat] at he ⊢
  exact he

/-! ### The diamond operators on the basis -/

private theorem kroneckerSym_zpow_reduce {d b : ℤ} (h : d.gcd b = 1) (r : ℤ) :
    (kroneckerSym d b : ℂ) ^ r = ((kroneckerSym d b ^ (r % 2).toNat : ℤ) : ℂ) := by
  have hsq : (kroneckerSym d b : ℂ) ^ (2 : ℕ) = 1 := sq_intCast_kroneckerSym_eq_one h
  have hn : (kroneckerSym d b : ℂ) ≠ 0 := by
    intro hz
    simp [hz] at hsq
  calc
    _ = (kroneckerSym d b : ℂ) ^ (r % 2 + 2 * (r / 2)) := by
      congr 1
      omega
    _ = _ := by
      rw [zpow_add₀ hn, zpow_mul, zpow_ofNat, hsq, one_zpow, mul_one, Int.cast_pow,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

/-- The slash of an eta piece by an element of Γ₀(40), with the character value computed as an
integer. -/
theorem piece_slash_of (i : Fin 5) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 40) (s : ℤ)
    (hgcd : ∀ δ ∈ (40 : ℕ).divisors, (δ : ℤ).gcd (γ 1 1) = 1)
    (hprod : ∏ δ ∈ (40 : ℕ).divisors,
      kroneckerSym (δ : ℤ) (γ 1 1) ^ (etaExponent i δ % 2).toNat = s) :
    (etaPiece i : ℍ → ℂ) ∣[(2 : ℤ)] γ = (s : ℂ) • (etaPiece i : ℍ → ℂ) := by
  rw [etaPiece, coe_etaQuotientCuspFormGammaDelta, TauCeti.ModularForm.etaQuotient_slash_eq_smul (eta_weight i)
    (eta_first_congruence i) (eta_second_congruence i) hγ]
  congr 1
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by simp), one_mul]
  have hp := congrArg (fun z : ℤ ↦ (z : ℂ)) hprod
  simp only [Int.cast_prod, Int.cast_pow] at hp
  rw [← hp]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  simpa only [Int.cast_pow] using kroneckerSym_zpow_reduce (hgcd δ hδ) (etaExponent i δ)

/-- An element of Γ₀(40) with lower-right entry 7. -/
def gamma7 : SL(2, ℤ) := ⟨!![23, 4; 40, 7], by norm_num [Matrix.det_fin_two_of]⟩

/-- An element of Γ₀(40) with lower-right entry 23 ≡ 7⁻¹. -/
def gamma23 : SL(2, ℤ) := ⟨!![7, 4; 40, 23], by norm_num [Matrix.det_fin_two_of]⟩

theorem gamma7_mem : gamma7 ∈ Gamma0 40 := by
  rw [Gamma0_mem]
  decide

theorem gamma23_mem : gamma23 ∈ Gamma0 40 := by
  rw [Gamma0_mem]
  decide

/-- The eigenvalues of ⟨7⟩ on the five eta pieces. -/
def pieceSign : Fin 5 → ℤ := ![1, 1, 1, -1, -1]

private theorem gcd7 : ∀ δ ∈ (40 : ℕ).divisors, (δ : ℤ).gcd 7 = 1 := by decide +kernel
private theorem gcd23 : ∀ δ ∈ (40 : ℕ).divisors, (δ : ℤ).gcd 23 = 1 := by decide +kernel
private theorem prod7 : ∀ i : Fin 5, ∏ δ ∈ (40 : ℕ).divisors,
    kroneckerSym (δ : ℤ) 7 ^ (etaExponent i δ % 2).toNat = pieceSign i := by decide +kernel
private theorem prod23 : ∀ i : Fin 5, ∏ δ ∈ (40 : ℕ).divisors,
    kroneckerSym (δ : ℤ) 23 ^ (etaExponent i δ % 2).toNat = pieceSign i := by decide +kernel

theorem piece_slash7 (i : Fin 5) :
    (etaPiece i : ℍ → ℂ) ∣[(2 : ℤ)] gamma7 = (pieceSign i : ℂ) • (etaPiece i : ℍ → ℂ) :=
  piece_slash_of i gamma7 gamma7_mem _ gcd7 (prod7 i)

theorem piece_slash23 (i : Fin 5) :
    (etaPiece i : ℍ → ℂ) ∣[(2 : ℤ)] gamma23 = (pieceSign i : ℂ) • (etaPiece i : ℍ → ℂ) :=
  piece_slash_of i gamma23 gamma23_mem _ gcd23 (prod23 i)

private theorem sign_compat : ∀ i j : Fin 5, etaMatrix i j * pieceSign j = signs i * etaMatrix i j := by
  decide +kernel

/-- A diamond acting on the eta pieces by `pieceSign` acts on the basis by `signs`. -/
private theorem diamond_etaCuspForm (d : (ZMod 40)ˣ) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 40)
    (hd : (Gamma0Map 40).toHomUnits ⟨γ, hγ⟩ = d)
    (hpiece : ∀ j, (etaPiece j : ℍ → ℂ) ∣[(2 : ℤ)] γ = (pieceSign j : ℂ) • (etaPiece j : ℍ → ℂ))
    (i : Fin 5) : diamondH gamma1_le_row17 row17_le_gamma0 d (etaCuspForm i) = (signs i : ℂ) • etaCuspForm i := by
  apply resH_injective gamma1_le_row17
  rw [resH_diamondH]
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 d ⟨γ, hγ⟩ hd]
  change (etaCuspForm i : ℍ → ℂ) ∣[(2 : ℤ)] γ = ⇑((signs i : ℂ) • etaCuspForm i)
  let slashLM : S40 →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun f := (f : ℍ → ℂ) ∣[(2 : ℤ)] γ
      map_add' f g := by simp [SlashAction.add_slash]
      map_smul' c f := by simp }
  let coeLM : S40 →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun f := f
      map_add' f g := by simp
      map_smul' c f := by simp }
  change slashLM (etaCuspForm i) = coeLM ((signs i : ℂ) • etaCuspForm i)
  rw [map_smul, etaCuspForm, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul]
  change _ • ((etaPiece j : ℍ → ℂ) ∣[(2 : ℤ)] γ) = _
  rw [hpiece, smul_smul, smul_smul]
  congr 1
  exact_mod_cast sign_compat i j

theorem E7_etaCuspForm (i : Fin 5) : E7 (etaCuspForm i) = (signs i : ℂ) • etaCuspForm i :=
  diamond_etaCuspForm d7 gamma7 gamma7_mem (Units.ext (by decide)) piece_slash7 i

theorem E7inv_etaCuspForm (i : Fin 5) :
    diamondH gamma1_le_row17 row17_le_gamma0 d7⁻¹ (etaCuspForm i) = (signs i : ℂ) • etaCuspForm i := by
  refine diamond_etaCuspForm d7⁻¹ gamma23 gamma23_mem ?_ piece_slash23 i
  rw [eq_inv_iff_mul_eq_one]
  exact Units.ext (by decide)

/-! ### The matrices -/

private theorem coeffLM_basis (i : Fin 5) (n : Fin 49) :
    coeffLM n.val (etaCuspForm i) = (jet i n : ℂ) := coeff_etaCuspForm i n

private theorem coeffLM_piece49 (i : Fin 5) : coeffLM 49 (etaPiece i) = (piece49 i : ℂ) := by
  rw [coeffLM_apply]
  change PowerSeries.coeff 49 (qExpansion 1 (etaPiece i)) = _
  rw [qExpansion_etaPiece, PowerSeries.coeff_map, coeff_etaSeries_49]
  rfl

theorem coeffLM_49 (i : Fin 5) : coeffLM 49 (etaCuspForm i) = (at49 i : ℂ) := by
  have h := congrArg (Int.cast : ℤ → ℂ) (at49_eq i)
  push_cast at h
  rw [← h, etaCuspForm, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, coeffLM_piece49, smul_eq_mul]

private theorem sample_values : ∀ j : Fin 5,
    sample j 0 = jet j 7 ∧ sample j 1 = jet j 14 ∧ sample j 2 = jet j 21 ∧
      sample j 3 = jet j 35 ∧ sample j 4 = at49 j + 7 * signs j * jet j 1 := by
  decide +kernel

private theorem coeff_T7_pivot (j k : Fin 5) :
    coeffLM (secSample k) (T7 (etaCuspForm j)) = (sample j k : ℂ) := by
  obtain ⟨s0, s1, s2, s3, s4⟩ := sample_values j
  fin_cases k
  · show coeffLM 1 (T7 (etaCuspForm j)) = (sample j 0 : ℂ)
    rw [coeff_T7, s0]
    norm_num
    exact coeffLM_basis j 7
  · show coeffLM 2 (T7 (etaCuspForm j)) = (sample j 1 : ℂ)
    rw [coeff_T7, s1]
    norm_num
    exact coeffLM_basis j 14
  · show coeffLM 3 (T7 (etaCuspForm j)) = (sample j 2 : ℂ)
    rw [coeff_T7, s2]
    norm_num
    exact coeffLM_basis j 21
  · show coeffLM 5 (T7 (etaCuspForm j)) = (sample j 3 : ℂ)
    rw [coeff_T7, s3]
    norm_num
    exact coeffLM_basis j 35
  · show coeffLM 7 (T7 (etaCuspForm j)) = (sample j 4 : ℂ)
    rw [coeff_T7, s4, E7_etaCuspForm, map_smul]
    norm_num
    rw [coeffLM_49, show (1 : ℕ) = (1 : Fin 49).val from rfl, coeffLM_basis]
    ring

/-- T₇ on the basis, by the columns of `t7`. -/
theorem T7_etaCuspForm (j : Fin 5) : T7 (etaCuspForm j) = ∑ i, (t7 i j : ℂ) • etaCuspForm i := by
  apply eq_of_pivots
  intro k
  rw [coeff_T7_pivot, map_sum]
  have h := congrArg (Int.cast : ℤ → ℂ) (samples j k)
  push_cast at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, coeffLM_basis, smul_eq_mul]

private theorem toMatrix_of_columns (f : Module.End ℂ S40) (M : Matrix (Fin 5) (Fin 5) ℤ)
    (hf : ∀ j, f (etaCuspForm j) = ∑ i, (M i j : ℂ) • etaCuspForm i) :
    LinearMap.toMatrix basis40 basis40 f = M.map (Int.castRingHom ℂ) := by
  ext i j
  rw [LinearMap.toMatrix_apply, basis40_apply, hf]
  simp_rw [← basis40_apply]
  rw [Module.Basis.repr_sum_self]
  rfl

/-- The matrix of T₇ in the basis of eta forms. -/
theorem toMatrix_T7 : LinearMap.toMatrix basis40 basis40 T7 = t7.map (Int.castRingHom ℂ) :=
  toMatrix_of_columns T7 t7 T7_etaCuspForm

private theorem diagonal_columns (f : Module.End ℂ S40)
    (hf : ∀ j, f (etaCuspForm j) = (signs j : ℂ) • etaCuspForm j) (j : Fin 5) :
    f (etaCuspForm j) = ∑ i, ((Matrix.diagonal signs) i j : ℂ) • etaCuspForm i := by
  rw [hf, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

/-- The matrix of ⟨7⟩. -/
theorem toMatrix_E7 :
    LinearMap.toMatrix basis40 basis40 E7 = (Matrix.diagonal signs).map (Int.castRingHom ℂ) :=
  toMatrix_of_columns E7 _ (diagonal_columns E7 E7_etaCuspForm)

theorem toMatrix_E7inv : LinearMap.toMatrix basis40 basis40 (diamondH gamma1_le_row17 row17_le_gamma0 d7⁻¹) =
    (Matrix.diagonal signs).map (Int.castRingHom ℂ) :=
  toMatrix_of_columns _ _ (diagonal_columns _ E7inv_etaCuspForm)

/-- The matrix of B = ⟨7⟩⁻¹T₇². -/
theorem toMatrix_B : LinearMap.toMatrix basis40 basis40 B =
    (Matrix.diagonal (![4, 4, 16, 4, 4] : Fin 5 → ℤ)).map (Int.castRingHom ℂ) := by
  rw [B_eq, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_E7inv, toMatrix_T7,
    ← normalized_square]
  simp only [Matrix.map_mul]

/-- B has characteristic polynomial (X − 4)⁴(X − 16). -/
theorem charpoly_B : B.charpoly = (X - 4) ^ 4 * (X - 16) := by
  rw [← LinearMap.charpoly_toMatrix B basis40, toMatrix_B, Matrix.diagonal_map (map_zero _),
    Matrix.charpoly_diagonal]
  simp [Fin.prod_univ_succ]
  ring

end
end Paper60.Row40Hecke
