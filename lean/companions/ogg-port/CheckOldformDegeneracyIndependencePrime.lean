import CheckOldformDegeneracyIndependence
import CheckOldformDegeneracyIndependenceBound
import CheckOldformDegeneracyIndependenceReverse
import Theorems.Thm_DualAssembly_injective_gram_of_forall_joint_eigenvector_mul
import Theorems.Thm_ModularCurve_moduleFinite_padicInt_tateModule_jOne
import Theorems.Thm_ModularCurve_finrankAlong_x1LevelInclBar_eq_finrankAlong_x1LevelSubstBar
import Theorems.Thm_ModularCurve_finrankAlong_heckeBetaOneBar
import Theorems.Thm_ModularCurve_JOne_pushforwardAlongHom_pullbackAlongHom_x1LevelInclBar_eq_finrankAlong_smul
import Theorems.Thm_ModularCurve_JOne_pushforwardAlongHom_pullbackAlongHom_x1LevelSubstBar_eq_finrankAlong_smul
import Theorems.Thm_ModularCurve_JOne_pushforwardAlongHom_x1LevelInclBar_pullbackAlongHom_x1LevelSubstBar_eq_finrankAlong_smul_heckeOperatorOneBar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke.PeriodTate Paper60.OggJacobianAudit
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

section Jacobian

variable (N q : ℕ) [NeZero N] [NeZero q] [Fact q.Prime] [NeZero (N * q)]

local notation "L" => JOne.degeneracyPullbackPair N (N * q) q
local notation "T" => heckeOperatorOneBar N (Subtype.mk q (Fact.out : q.Prime))
local notation "δ" => diamondOneBar N q

/-- The two pushforwards paired with the native degeneracy pullbacks have the
degree and mixed Hecke entries in the prime-level Gram matrix. -/
theorem exists_primeDegeneracyPushforward (hqN : ¬ q ∣ N) :
    ∃ (P Q : JOne (N * q) →+ JOne N) (c : ℕ), 0 < c ∧
      (∀ x, P (L 0 x) = ((q + 1) * c) • x) ∧
      (∀ x, Q (L 1 x) = ((q + 1) * c) • x) ∧
      (∀ x, P (L 1 x) = c • T x) ∧
      ∀ x, δ (Q (L 0 x)) = P (L 1 x) := by
  obtain ⟨_, hβ, h₁, h₂, hP, hFI₁, hFI₂⟩ := JOne.degeneracyPullbackInputs N q (N * q) (dvd_refl _)
  have := hP
  let α := x1LevelInclBar ℚbar (dvd_mul_right N q)
  let β := x1LevelSubstBar ℚbar q (dvd_refl (N * q))
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackInputs.X1DPIInputs in
  have hfin₁ : FiniteAlong ℚbar α := finiteAlong_incl N (N * q) (dvd_mul_right N q)
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackInputs.X1DPIInputs in
  have hfin₂ : FiniteAlong ℚbar β := finiteAlong_subst N q (N * q) (dvd_refl _)
  have hN₁ := normFormulaAlong α hfin₁ (separableAlong_of_charZero α h₁)
  have hN₂ := normFormulaAlong β hfin₂ (separableAlong_of_charZero β h₂)
  let c := finrankAlong ℚbar (x1x0LevelInclBar ℚbar q (dvd_refl (N * q)))
  have hEq : finrankAlong ℚbar α = finrankAlong ℚbar β :=
    finrankAlong_x1LevelInclBar_eq_finrankAlong_x1LevelSubstBar N q hqN
  have hDeg : finrankAlong ℚbar β = (q + 1) * c := by
    change finrankAlong ℚbar ((x1x0LevelInclBar ℚbar q (dvd_refl (N * q))).comp
      (heckeBetaOneBar ℚbar N q)) = _
    rw [finrankAlong_comp, finrankAlong_heckeBetaOneBar ℚbar N q hβ, ite_eq_right hqN]
  have hPos : 0 < finrankAlong ℚbar β := by
    let := algebraAlong β
    have : Module.Finite (x1FunctionFieldBar N) (x1FunctionFieldBar (N * q)) := hfin₂
    exact Module.finrank_pos
  have hc : 0 < c := by
    rw [hDeg] at hPos
    exact Nat.pos_of_ne_zero fun hc => by simp only [hc, mul_zero, Nat.lt_irrefl] at hPos
  let P := Pic0.pushforwardAlongHom α h₁ hfin₁ hN₁
  let Q := Pic0.pushforwardAlongHom β h₂ hfin₂ hN₂
  have hL := JOne.degeneracyPullbackPair_eq (dvd_refl (N * q)) hβ h₁ h₂ hFI₁ hFI₂
  refine ⟨P, Q, c, hc, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hL, Matrix.cons_val_zero]
    have hh := JOne.pushforwardAlongHom_pullbackAlongHom_x1LevelInclBar_eq_finrankAlong_smul
      N q hqN h₁ h₂ hFI₁ hFI₂ hfin₁ hfin₂ hN₁ hN₂ x
    change P (Pic0.pullbackAlongHom α h₁ hFI₁ x) = (finrankAlong ℚbar α : ℤ) • x at hh
    simpa only [hEq, hDeg, natCast_zsmul] using hh
  · intro x
    rw [hL, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hh := JOne.pushforwardAlongHom_pullbackAlongHom_x1LevelSubstBar_eq_finrankAlong_smul
      N q hqN h₁ h₂ hFI₁ hFI₂ hfin₁ hfin₂ hN₁ hN₂ x
    change Q (Pic0.pullbackAlongHom β h₂ hFI₂ x) = (finrankAlong ℚbar β : ℤ) • x at hh
    simpa only [hDeg, natCast_zsmul] using hh
  · intro x
    rw [hL, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (JOne.pushforwardAlongHom_x1LevelInclBar_pullbackAlongHom_x1LevelSubstBar_eq_finrankAlong_smul_heckeOperatorOneBar
      N q hqN h₁ h₂ hFI₁ hFI₂ hfin₁ hfin₂ hN₁ hN₂ x).trans (natCast_zsmul _ _)
  · intro x
    simp only [hL, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact onePrimeDegeneracy_reverse N q hqN h₁ h₂ hFI₁ hFI₂ hfin₁ hfin₂ hN₁ hN₂ x

end Jacobian

section Tate

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℤ_[p] k]

omit [CharZero k] in
private theorem baseChangedTate_comp {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) :
    baseChangedTateMap p k (g.comp f) = (baseChangedTateMap p k g).comp (baseChangedTateMap p k f) := by
  change (tateMap p (g.comp f)).baseChange k = (tateMap p g).baseChange k ∘ₗ (tateMap p f).baseChange k
  rw [← LinearMap.baseChange_comp]
  rfl

omit [CharZero k] in
private theorem baseChangedTate_id (A : Type) [AddCommGroup A] :
    baseChangedTateMap p k (AddMonoidHom.id A) = LinearMap.id := by
  change (tateMap p (AddMonoidHom.id A)).baseChange k = LinearMap.id
  rw [show tateMap p (AddMonoidHom.id A) = LinearMap.id from
    LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl), LinearMap.baseChange_id]

variable (N q : ℕ) [NeZero N] [NeZero q] [Fact q.Prime] [NeZero (N * q)]

local notation "V[" n "]" => k ⊗[ℤ_[p]] TateModule p (JOne n)
local notation "L" => oneDegeneracyTate N (N * q) q p k
local notation "T" => oneHeckeTate N p k (Subtype.mk q (Fact.out : q.Prime))
local notation "δ" => oneDiamondTate N p k q

omit [CharZero k] in
private theorem exists_primeDegeneracyTateGram (hqN : ¬ q ∣ N) :
    ∃ (P Q : V[N * q] →ₗ[k] V[N]) (c : ℕ), 0 < c ∧
      P.comp (L 0) = (((q + 1) * c : ℕ) : k) • LinearMap.id ∧
      Q.comp (L 1) = (((q + 1) * c : ℕ) : k) • LinearMap.id ∧
      P.comp (L 1) = (c : k) • T ∧ (δ).comp (Q.comp (L 0)) = (c : k) • T := by
  obtain ⟨P, Q, c, hc, hAA, hBB, hAB, hBA⟩ := exists_primeDegeneracyPushforward N q hqN
  refine ⟨baseChangedTateMap p k P, baseChangedTateMap p k Q, c, hc, ?_, ?_, ?_, ?_⟩
  · unfold oneDegeneracyTate
    rw [← baseChangedTate_comp, show P.comp _ = ((q + 1) * c) • AddMonoidHom.id (JOne N) from
      AddMonoidHom.ext hAA, map_nsmul, baseChangedTate_id, Nat.cast_smul_eq_nsmul]
  · unfold oneDegeneracyTate
    rw [← baseChangedTate_comp, show Q.comp _ = ((q + 1) * c) • AddMonoidHom.id (JOne N) from
      AddMonoidHom.ext hBB, map_nsmul, baseChangedTate_id, Nat.cast_smul_eq_nsmul]
  · unfold oneDegeneracyTate oneHeckeTate
    rw [← baseChangedTate_comp, show P.comp _ = c • (heckeOperatorOneBar N ⟨q, Fact.out⟩).toAddMonoidHom from
      AddMonoidHom.ext hAB, map_nsmul, Nat.cast_smul_eq_nsmul]
  · unfold oneDegeneracyTate oneHeckeTate oneDiamondTate
    have hQ : (diamondOneBar N q).toAddMonoidHom.comp
        (Q.comp (JOne.degeneracyPullbackPair N (N * q) q 0)) =
          c • (heckeOperatorOneBar N ⟨q, Fact.out⟩).toAddMonoidHom :=
      AddMonoidHom.ext fun x => (hBA x).trans (hAB x)
    rw [← baseChangedTate_comp, ← baseChangedTate_comp, hQ, map_nsmul, Nat.cast_smul_eq_nsmul]

/-- For a good prime at the lower level, the two actual pullbacks are linearly
independent on a joint eigenspace with nonzero degeneracy Gram determinant. -/
theorem onePrimeDegeneracyTateCoproduct_injective_of_eigenvalues (hqN : ¬ q ∣ N)
    (E : Submodule k V[N]) (a e : k) (hdet : a ^ 2 ≠ (((q + 1 : ℕ) : k)) ^ 2 * e)
    (hT : ∀ x ∈ E, T x = a • x) (hδ : ∀ x ∈ E, δ x = e • x) :
    Function.Injective (((L 0).comp E.subtype).coprod ((L 1).comp E.subtype)) := by
  obtain ⟨P, Q, c, hc, hAA, hBB, hAB, hBA⟩ := exists_primeDegeneracyTateGram p k N q hqN
  have hc' : (c : k) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hDiag : (((q + 1) * c : ℕ) : k) = ((q + 1 : ℕ) : k) * (c : k) := Nat.cast_mul _ _
  have hDet' : ((c : k) * a) ^ 2 ≠ (((q + 1) * c : ℕ) : k) ^ 2 * e := by
    intro he
    apply hdet
    apply mul_left_cancel₀ (pow_ne_zero 2 hc')
    rw [hDiag] at he
    linear_combination he
  exact degeneracyCoproduct_injective_of_gram _ _ P Q ((c : k) • T) δ
    _ _ _ (Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.succ_pos _) hc).ne') hDet' hAA hBB hAB hBA E
    (fun x hx => by rw [LinearMap.smul_apply, hT x hx, smul_smul]) hδ

variable [IsAlgClosed k] (H : Subgroup (ZMod N)ˣ) (K : Subgroup (ZMod (N * q))ˣ)

local notation "VΔ[" n "," U "]" => k ⊗[ℤ_[p]] TateModule p (JH n U)

/-- At an added prime away from the lower level, the two actual pullbacks are
jointly injective on the entire scalar-extended `J₁(N)` Tate module. -/
theorem onePrimeDegeneracyTateCoproduct_injective (hqN : ¬ q ∣ N) :
    Function.Injective ((L 0).coprod (L 1)) := by
  have : Module.Finite ℤ_[p] (TateModule p (JOne N)) := moduleFinite_padicInt_tateModule_jOne N p
  have : FiniteDimensional k V[N] := Module.Finite.base_change ℤ_[p] k _
  obtain ⟨P, Q, c, hc, hAA, hBB, hAB, hBA⟩ := exists_primeDegeneracyTateGram p k N q hqN
  let d : k := (((q + 1) * c : ℕ) : k)
  let A : Module.End k V[N] := (c : k) • T
  let B : Module.End k V[N] := Q.comp (L 0)
  have hc' : (c : k) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.succ_pos _) hc).ne'
  have hDB : δ * B = A := hBA
  have hDinj : Function.Injective δ := by
    let g := SemilinearAut.ofAlgAut (diamondAutBar N q)
    let inv := DistribSMul.toAddMonoidHom (JOne N) g⁻¹
    have hInv : inv.comp (diamondOneBar N q).toAddMonoidHom = AddMonoidHom.id (JOne N) := by
      apply AddMonoidHom.ext
      intro x
      change g⁻¹ • (g • x) = x
      exact inv_smul_smul g x
    have h := congrArg (baseChangedTateMap p k) hInv
    rw [baseChangedTate_comp, baseChangedTate_id] at h
    intro x y he
    have hx := LinearMap.congr_fun h x
    have hy := LinearMap.congr_fun h y
    exact hx.symm.trans ((congrArg (baseChangedTateMap p k inv) he).trans hy)
  have hTD : Commute T δ := by
    let T₀ := heckeOperatorOneBar N (Subtype.mk q (Fact.out : q.Prime))
    let D₀ := diamondOneBar N q
    have h₀ := heckeDiamondCommuteBar N (.inl ⟨q, Fact.out⟩) (.inr q)
    rw [heckeDiamondGenBar_inl, heckeDiamondGenBar_inr] at h₀
    have hcomp : T₀.toAddMonoidHom.comp D₀.toAddMonoidHom =
        D₀.toAddMonoidHom.comp T₀.toAddMonoidHom := AddMonoidHom.ext (LinearMap.congr_fun h₀)
    have h := congrArg (baseChangedTateMap p k) hcomp
    rw [baseChangedTate_comp, baseChangedTate_comp] at h
    exact h
  have hABcomm : Commute A B := by
    have hδA : Commute δ A := hTD.symm.smul_right _
    change A * B = B * A
    apply LinearMap.ext
    intro x
    apply hDinj
    change (δ * (A * B)) x = (δ * (B * A)) x
    calc
      (δ * (A * B)) x = ((δ * A) * B) x := by rw [mul_assoc]
      _ = ((A * δ) * B) x := by rw [hδA.eq]
      _ = (A * A) x := by rw [mul_assoc, hDB]
      _ = (δ * (B * A)) x := by rw [← mul_assoc, hDB]
  have hEig (v : V[N]) (a b : k) (hv : v ≠ 0) (hAv : A v = a • v) (hBv : B v = b • v) :
      a * b ≠ d ^ 2 := by
    intro he
    have hb : b ≠ 0 := fun h => (pow_ne_zero 2 hd) (by rw [h, mul_zero] at he; exact he.symm)
    have hTv : T v = (a / (c : k)) • v := by
      change (c : k) • T v = a • v at hAv
      have h := congrArg (fun z : V[N] => (c : k)⁻¹ • z) hAv
      simpa only [smul_smul, inv_mul_cancel₀ hc', one_smul, div_eq_inv_mul] using h
    have hDv : δ v = (a / b) • v := by
      have h := LinearMap.congr_fun hDB v
      change δ (B v) = A v at h
      rw [hBv, map_smul, hAv] at h
      have h' := congrArg (fun z : V[N] => b⁻¹ • z) h
      simpa only [smul_smul, inv_mul_cancel₀ hb, one_smul, div_eq_inv_mul] using h'
    apply oneHecke_eigenvalue_sq_ne_prime_add_one_sq_mul N p k
      ⟨q, Fact.out⟩ hqN v (a / (c : k)) (a / b) hv hTv hDv
    change a * b = (((q + 1) * c : ℕ) : k) ^ 2 at he
    rw [Nat.cast_mul] at he
    field_simp
    linear_combination a * he
  open P2MW.S_DualAssembly_injective_gram_of_forall_joint_eigenvector_mul.DualAssembly in
  have hS := injective_sq_sub_mul_of_forall_joint_eigenvector d A B hABcomm hEig
  open P2MW.S_DualAssembly_injective_gram_of_forall_joint_eigenvector_mul.DualAssembly in
  have hG := injective_block_of_injective_sq_sub_mul' d
    (fun z hz => (smul_eq_zero.mp hz).resolve_left hd) A B hS
  intro x y he
  apply hG
  change L 0 x.1 + L 1 x.2 = L 0 y.1 + L 1 y.2 at he
  have hp := congrArg P he
  have hq := congrArg Q he
  rw [map_add, map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, hAA, hAB] at hp
  rw [map_add, map_add, ← LinearMap.comp_apply Q (L 1), ← LinearMap.comp_apply Q (L 1), hBB] at hq
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at hp hq
  exact Prod.ext hp hq

/-- Joint injectivity of the two prime-level maps on an intermediate Tate
eigenspace. The maps are specified by their compositions with the canonical
inclusions into the level-one-marked Tate modules. -/
theorem intermediatePrimeDegeneracyTateCoproduct_injective (hqN : ¬ q ∣ N)
    (A B : VΔ[N, H] →ₗ[k] VΔ[N * q, K])
    (hA : ∀ x, baseChangedTateMap p k (intermediatePullback (N * q) K) (A x) =
      L 0 (baseChangedTateMap p k (intermediatePullback N H) x))
    (hB : ∀ x, baseChangedTateMap p k (intermediatePullback (N * q) K) (B x) =
      L 1 (baseChangedTateMap p k (intermediatePullback N H) x))
    (E : Submodule k VΔ[N, H]) (a e : k)
    (hT : ∀ x ∈ E, intermediateHeckeTate N H p k ⟨q, Fact.out⟩ x = a • x)
    (hδ : ∀ x ∈ E, intermediateDiamondTate N H p k
      (ZMod.unitOfCoprime q ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hqN)) x = e • x) :
    Function.Injective ((A.comp E.subtype).coprod (B.comp E.subtype)) := by
  classical
  by_cases hempty : E = ⊥
  · intro x y _
    subst E
    exact Subsingleton.elim x y
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ E, v ≠ 0 := by
    by_contra! h
    exact hempty ((Submodule.eq_bot_iff E).mpr h)
  have hdet := intermediateHecke_eigenvalue_sq_ne_prime_add_one_sq_mul N H p k
    ⟨q, Fact.out⟩ hqN _ v a e hv0 (hT v hv) (hδ v hv)
  obtain ⟨eN, heN, _, htN, hdN⟩ := exists_intermediateTateEquiv_diamondFixed_operators N H p k
  let F : VΔ[N, H] →ₗ[k] V[N] := baseChangedTateMap p k (intermediatePullback N H)
  have hF (x : VΔ[N, H]) : F x = (eN x : V[N]) := (heN x).symm
  have hFinj : Function.Injective F := by
    intro x y heq
    apply eN.injective
    exact Subtype.ext (by rw [← hF, ← hF, heq])
  let E' := E.map F
  have hT' (x : V[N]) (hx : x ∈ E') : T x = a • x := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hF, htN _ hqN, hT y hy, map_smul]
    rfl
  have hδ' (x : V[N]) (hx : x ∈ E') : δ x = e • x := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hF, hdN q ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hqN), hδ y hy, map_smul]
    rfl
  have hg := onePrimeDegeneracyTateCoproduct_injective_of_eigenvalues p k N q hqN E' a e hdet hT' hδ'
  intro x y heq
  let f : E → E' := fun z => ⟨F z, Submodule.mem_map_of_mem z.property⟩
  have hxy : (f x.1, f x.2) = (f y.1, f y.2) := by
    apply hg
    change L 0 (F x.1) + L 1 (F x.2) = L 0 (F y.1) + L 1 (F y.2)
    have h := congrArg (baseChangedTateMap p k (intermediatePullback (N * q) K)) heq
    change (baseChangedTateMap p k (intermediatePullback (N * q) K)) (A x.1 + B x.2) =
      (baseChangedTateMap p k (intermediatePullback (N * q) K)) (A y.1 + B y.2) at h
    simpa only [map_add, hA, hB] using h
  exact Prod.ext (Subtype.ext (hFinj (congrArg (fun z : E' × E' => (z.1 : V[N])) hxy)))
    (Subtype.ext (hFinj (congrArg (fun z : E' × E' => (z.2 : V[N])) hxy)))

#print axioms exists_primeDegeneracyPushforward
#print axioms onePrimeDegeneracyTateCoproduct_injective_of_eigenvalues
#print axioms onePrimeDegeneracyTateCoproduct_injective
#print axioms intermediatePrimeDegeneracyTateCoproduct_injective

end Tate
end
end Paper60.OggPort
