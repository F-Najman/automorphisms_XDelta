import CheckIntermediateTateInvariants
import Theorems.Thm_ModularCurve_JOne_degeneracyPullbackInputs
import Theorems.Thm_ModularCurve_JOne_degeneracyPullbackPair_galois_smul
import Theorems.Thm_ModularCurve_JOne_degeneracyPullbackPair_comm_diamondOneBar
import Theorems.Thm_ModularCurve_frobeniusQuadratic_tateModule_jOne
import Theorems.Thm_ModularCurve_heckeDiamondCommuteBar
import Theorems.Thm_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

/-! Degeneracy pullback on the arithmetic Fourier models of `J₁(N)`. -/

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke.PeriodTate Paper60.OggJacobianAudit
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

section Jacobian

variable {N M t : ℕ} [NeZero N] [NeZero M] [NeZero t]

omit [NeZero N] in
private theorem levelPushforward_pullback (φ : x1FunctionFieldBar N →ₐ[ℚbar] x1FunctionFieldBar M)
    (hint : φ.toRingHom.IsIntegral) (hfin : FiniteAlong ℚbar φ)
    [HasPrincipalDivisors ℚbar (x1FunctionFieldBar M)]
    (hFI : FundamentalIdentityAlong ℚbar φ hint) :
    ∃ (push : JOne M →+ JOne N) (d : ℕ), 0 < d ∧
      ∀ x : JOne N, push (Pic0.pullbackAlongHom φ hint hFI x) = d • x := by
  have hsep := separableAlong_of_charZero φ hint
  have hN := normFormulaAlong φ hfin hsep
  refine ⟨Pic0.pushforwardAlongHom φ hint hfin hN, finrankAlong ℚbar φ, ?_, ?_⟩
  · let := algebraAlong φ
    have : Module.Finite (x1FunctionFieldBar N) (x1FunctionFieldBar M) := hfin
    exact Module.finrank_pos
  · open P2MW.S_ModularCurve_JH_exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq.K1Transfer in
    apply pushforwardAlongHom_pullbackAlongHom
    have hf (w : Place ℚbar (x1FunctionFieldBar M)) : w.inertiaDegAlong φ hint = 1 :=
      inertiaDegAlong_eq_one_laurentBaseChange_qExpFunctionFieldC (L := ℚbar)
        (CongruenceSubgroup.Gamma1 M) (by simp [CongruenceSubgroup.Gamma1_mem, ModularGroup.T])
        (x1FunctionField M) rfl φ hint w
    intro D
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D E hD hE => rw [map_add, map_add, hD, hE, smul_add]
    | single v n =>
      simpa only [Divisor.correspondence_apply] using
        Divisor.correspondence_single_eq_finrankAlong_smul φ φ hint hint hfin hsep v
          (fun w hw => Place.mem_fiberAlong.mp hw) (fun w _ => hf w) (fun w _ => hf w) n

private theorem degeneracyPullback_has_pushforward (h : N * t ∣ M) (i : Fin 2) :
    ∃ (push : JOne M →+ JOne N) (d : ℕ), 0 < d ∧
      ∀ x : JOne N, push (JOne.degeneracyPullbackPair N M t i x) = d • x := by
  obtain ⟨_, hβ, h₁, h₂, hP, hFI₁, hFI₂⟩ := JOne.degeneracyPullbackInputs N t M h
  have := hP
  rw [JOne.degeneracyPullbackPair_eq h hβ h₁ h₂ hFI₁ hFI₂]
  revert i
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackInputs.X1DPIInputs in
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Matrix.cons_val_zero]
    exact levelPushforward_pullback _ h₁ (finiteAlong_incl N M _) hFI₁
  · simp only [Matrix.cons_val_one]
    exact levelPushforward_pullback _ h₂ (finiteAlong_subst N t M h) hFI₂

private theorem degeneracyPullback_diamond (h : N * t ∣ M) (d : ℕ) (hd : d.Coprime M)
    (i : Fin 2) (x : JOne N) :
    JOne.degeneracyPullbackPair N M t i (diamondOneBar N d x) =
      diamondOneBar M d (JOne.degeneracyPullbackPair N M t i x) := by
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackPair_comm_diamondOneBar.X1DegDiamond in
  have hIncl := intertwines_incl N M (heckeDiamondInputsAll N) (heckeDiamondInputsAll M) d hd
    ((dvd_mul_right N t).trans h)
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackPair_comm_diamondOneBar.X1DegDiamond in
  have hSubst := intertwines_subst N M (heckeDiamondInputsAll N) (heckeDiamondInputsAll M) d hd t h
  obtain ⟨_, hβ, h₁, h₂, hP, hFI₁, hFI₂⟩ := JOne.degeneracyPullbackInputs N t M h
  have := hP
  rw [JOne.degeneracyPullbackPair_eq h hβ h₁ h₂ hFI₁ hFI₂, diamondOneBar_apply,
    diamondOneBar_apply]
  revert i
  open P2MW.S_ModularCurve_JOne_degeneracyPullbackPair_comm_diamondOneBar.X1DegDiamond in
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Matrix.cons_val_zero]
    exact pullbackAlongHom_smul _ h₁ hFI₁ hIncl x
  · simp only [Matrix.cons_val_one]
    exact pullbackAlongHom_smul _ h₂ hFI₂ hSubst x

end Jacobian

section Tate

variable (N M t : ℕ) [NeZero t] (p : ℕ) [Fact p.Prime]
variable (k : Type) [Field k] [Algebra ℤ_[p] k]

local notation "V[" n "]" => k ⊗[ℤ_[p]] TateModule p (JOne n)

/-- The two actual Jacobian degeneracy pullbacks on the scalar-extended Tate module. -/
def oneDegeneracyTate (i : Fin 2) : V[N] →ₗ[k] V[M] :=
  baseChangedTateMap p k (JOne.degeneracyPullbackPair N M t i)

theorem oneDegeneracyTate_galois (i : Fin 2) (s : Gal) (x : V[N]) :
    oneDegeneracyTate N M t p k i (oneGaloisTate N p k s x) =
      oneGaloisTate M p k s (oneDegeneracyTate N M t p k i x) :=
  baseChangedTateMap_intertwines p k (JOne.degeneracyPullbackPair N M t i)
    (DistribSMul.toAddMonoidHom (JOne N) s) (DistribSMul.toAddMonoidHom (JOne M) s)
    (JOne.degeneracyPullbackPair_galois_smul N M t i s) x

variable [NeZero N] [NeZero M]

/-- Each level degeneracy pullback is injective on the coefficient-extended Tate module. -/
theorem oneDegeneracyTate_injective [CharZero k] (h : N * t ∣ M) (i : Fin 2) :
    Function.Injective (oneDegeneracyTate N M t p k i) := by
  obtain ⟨push, d, hd, hpush⟩ := degeneracyPullback_has_pushforward h i
  let pull := JOne.degeneracyPullbackPair N M t i
  have hcomp : (baseChangedTateMap p k push).comp (baseChangedTateMap p k pull) =
      d • LinearMap.id := by
    change (tateMap p push).baseChange k ∘ₗ (tateMap p pull).baseChange k = d • LinearMap.id
    have hcomp' : (tateMap p push).comp (tateMap p pull) = d • LinearMap.id := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext n
      change push (pull (x.1 n)) = ((d • x : TateModule p (JOne N)) : ℕ → JOne N) n
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], TateModule.natCast_padicInt_smul_apply, natCast_zsmul]
      exact hpush _
    have hb := congrArg (LinearMap.baseChangeHom ℤ_[p] k (TateModule p (JOne N))
      (TateModule p (JOne N))) hcomp'
    simpa only [LinearMap.baseChangeHom_apply, LinearMap.baseChange_comp, map_nsmul,
      LinearMap.baseChange_id] using hb
  intro x y heq
  have he := congrArg (baseChangedTateMap p k push) heq
  change ((baseChangedTateMap p k push).comp (baseChangedTateMap p k pull)) x =
    ((baseChangedTateMap p k push).comp (baseChangedTateMap p k pull)) y at he
  rw [hcomp, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.id_apply,
    ← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k] at he
  have inv := congrArg (fun z : V[N] => (d : k)⁻¹ • z) he
  simpa only [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne' : (d : k) ≠ 0), one_smul] using inv

theorem oneDegeneracyTate_diamond (h : N * t ∣ M) (d : ℕ) (hd : d.Coprime M)
    (i : Fin 2) (x : V[N]) :
    oneDegeneracyTate N M t p k i (oneDiamondTate N p k d x) =
      oneDiamondTate M p k d (oneDegeneracyTate N M t p k i x) :=
  baseChangedTateMap_intertwines p k (JOne.degeneracyPullbackPair N M t i) _ _
    (degeneracyPullback_diamond h d hd i) x

set_option linter.style.haveILetI false in
private theorem oneTate_frobenius (n : ℕ) [NeZero n] (q : Nat.Primes) (hq : ¬ (q : ℕ) ∣ n * p)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime q) (s : Gal) (hs : A.IsFrobeniusAt s q) :
    (oneDiamondTate n p k q).comp ((oneGaloisTate n p k s).comp (oneGaloisTate n p k s)) -
      (oneHeckeTate n p k q).comp (oneGaloisTate n p k s) + (q : ℕ) • LinearMap.id = 0 := by
  letI := heckeModuleOneBar n
  let D := TateModule.rep p (JOne n) HeckeAlgOne (diamondGen q)
  let T := TateModule.rep p (JOne n) HeckeAlgOne (heckeGenOne q)
  let F := TateModule.rep p (JOne n) Gal s
  have hQ : D.comp (F.comp F) - T.comp F + (q : ℕ) • LinearMap.id = 0 := by
    ext x : 1
    have hq' : (⟨(q : ℕ), q.prop⟩ : Nat.Primes) = q := Subtype.ext rfl
    simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.zero_apply, D, T, F, hq'] using
      frobeniusQuadratic_tateModule_jOne n p (heckeDiamondCommuteBar n) q.prop hq A hA s hs x
  have hD : D.baseChange k = oneDiamondTate n p k q := by
    congr 1
    refine LinearMap.ext fun x => Subtype.ext (funext fun j => ?_)
    change (diamondGen q : HeckeAlgOne) • (x : ℕ → JOne n) j = diamondOneBar n q (x.1 j)
    exact heckeModuleOneBar_diamondGen_smul (heckeDiamondCommuteBar n) q (x.1 j)
  have hT : T.baseChange k = oneHeckeTate n p k q := by
    congr 1
    refine LinearMap.ext fun x => Subtype.ext (funext fun j => ?_)
    change (heckeGenOne q : HeckeAlgOne) • (x : ℕ → JOne n) j = heckeOperatorOneBar n q (x.1 j)
    exact heckeModuleOneBar_heckeGenOne_smul (heckeDiamondCommuteBar n) q (x.1 j)
  have hb := congrArg (LinearMap.baseChangeHom ℤ_[p] k (TateModule p (JOne n))
    (TateModule p (JOne n))) hQ
  simpa only [map_add, map_nsmul, map_zero,
    LinearMap.baseChangeHom_apply, LinearMap.baseChange_sub, LinearMap.baseChange_comp,
    LinearMap.baseChange_id, hD, hT, F] using hb

/-- Both degeneracy pullbacks commute with the good Hecke operators away from the
Tate prime, for any divisibility `N * t ∣ M`. -/
theorem oneDegeneracyTate_hecke (h : N * t ∣ M) (q : Nat.Primes)
    (hqM : ¬ (q : ℕ) ∣ M) (hqp : (q : ℕ) ≠ p) (i : Fin 2) (x : V[N]) :
    oneDegeneracyTate N M t p k i (oneHeckeTate N p k q x) =
      oneHeckeTate M p k q (oneDegeneracyTate N M t p k i x) := by
  have hqMp : ¬ (q : ℕ) ∣ M * p := fun hq => (q.prop.dvd_mul.mp hq).elim hqM
    (fun hqp' => hqp ((Nat.prime_dvd_prime_iff_eq q.prop Fact.out).mp hqp'))
  have hqNp : ¬ (q : ℕ) ∣ N * p := fun hq => hqMp
    (hq.trans (Nat.mul_dvd_mul_right ((dvd_mul_right N t).trans h) p))
  obtain ⟨A, s, hA, hs⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure q
  let y := oneGaloisTate N p k s⁻¹ x
  have hsy : oneGaloisTate N p k s y = x := by
    change (TateModule.rep p (JOne N) Gal s).baseChange k
      ((TateModule.rep p (JOne N) Gal s⁻¹).baseChange k x) = x
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← Module.End.mul_eq_comp,
      ← map_mul, mul_inv_cancel, map_one, Module.End.one_eq_id, LinearMap.baseChange_id,
      LinearMap.id_apply]
  let D := oneDegeneracyTate N M t p k i
  have hg (z : V[N]) : D (oneGaloisTate N p k s z) = oneGaloisTate M p k s (D z) :=
    oneDegeneracyTate_galois N M t p k i s z
  have hd (z : V[N]) : D (oneDiamondTate N p k q z) = oneDiamondTate M p k q (D z) :=
    oneDegeneracyTate_diamond N M t p k h q ((q.prop.coprime_iff_not_dvd).mpr hqM) i z
  have hn := LinearMap.congr_fun (oneTate_frobenius p k N q hqNp A hA s hs) y
  have hm := LinearMap.congr_fun (oneTate_frobenius p k M q hqMp A hA s hs) (D y)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.zero_apply] at hn hm
  have hD := congrArg D hn
  rw [map_add, map_sub, map_nsmul, hd, hg, hg, map_zero] at hD
  have hc := hD.trans hm.symm
  have he := sub_right_inj.mp (add_right_cancel hc)
  rw [← hg y, hsy] at he
  exact he

end Tate

section Intermediate

variable {N M t : ℕ} [NeZero N] [NeZero M] [NeZero t]
variable (H : Subgroup (ZMod N)ˣ) (K : Subgroup (ZMod M)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℤ_[p] k]

local notation "V₁[" n "]" => k ⊗[ℤ_[p]] TateModule p (JOne n)
local notation "VΔ[" n "," U "]" => k ⊗[ℤ_[p]] TateModule p (JH n U)

/-- Restriction of the actual `J₁` degeneracy map to the two intermediate Jacobians.
Diamond labels on the lower level are reductions of the upper-level labels. -/
theorem exists_intermediateDegeneracyTate (h : N * t ∣ M)
    (hK : ∀ u ∈ K, ZMod.unitsMap ((dvd_mul_right N t).trans h) u ∈ H) (i : Fin 2) :
    ∃ D : VΔ[N, H] →ₗ[k] VΔ[M, K], Function.Injective D ∧
      (∀ x, baseChangedTateMap p k (intermediatePullback M K) (D x) =
        oneDegeneracyTate N M t p k i (baseChangedTateMap p k (intermediatePullback N H) x)) ∧
      (∀ (s : Gal) (x : VΔ[N, H]),
        D ((JH.tateGaloisRep N H p s).baseChange k x) = (JH.tateGaloisRep M K p s).baseChange k (D x)) ∧
      (∀ (q : Nat.Primes), ¬ (q : ℕ) ∣ M → (q : ℕ) ≠ p → ∀ x,
        D (intermediateHeckeTate N H p k q x) = intermediateHeckeTate M K p k q (D x)) ∧
      ∀ (d : ℕ) (hd : d.Coprime M) (x : VΔ[N, H]),
        D (intermediateDiamondTate N H p k
          (ZMod.unitOfCoprime d (hd.coprime_dvd_right ((dvd_mul_right N t).trans h))) x) =
        intermediateDiamondTate M K p k (ZMod.unitOfCoprime d hd) (D x) := by
  let hNM : N ∣ M := (dvd_mul_right N t).trans h
  obtain ⟨eN, heN, hgN, htN, hdN⟩ := exists_intermediateTateEquiv_diamondFixed_operators N H p k
  obtain ⟨eM, heM, hgM, htM, hdM⟩ := exists_intermediateTateEquiv_diamondFixed_operators M K p k
  let P := oneDegeneracyTate N M t p k i
  have hP (x : VΔ[N, H]) : P (eN x : V₁[N]) ∈ diamondFixedTateSubmodule M K p k := by
    refine (mem_diamondFixedTateSubmodule M K p k _).mpr fun u => ?_
    let d := diamondRepresentative M u
    let v : H := ⟨ZMod.unitsMap hNM u.val, hK u.val u.property⟩
    have hd : d.Coprime M := ZMod.val_coe_unit_coprime u.val
    have hv : (diamondRepresentative N v : ZMod N) = (d : ZMod N) := by
      rw [show (diamondRepresentative N v : ZMod N) = (v.val : ZMod N) from ZMod.natCast_zmod_val _]
      change ZMod.castHom hNM (ZMod N) (u.val : ZMod M) = (d : ZMod N)
      rw [← ZMod.natCast_zmod_val (u.val : ZMod M), map_natCast]
      rfl
    have hDv : oneDiamondTate N p k (diamondRepresentative N v) = oneDiamondTate N p k d := by
      have hDiamond : diamondOneBar N (diamondRepresentative N v) = diamondOneBar N d :=
        diamondOneBar_eq_of_natCast_eq N (ZMod.val_coe_unit_coprime v.val)
          (hd.coprime_dvd_right hNM) hv
      unfold oneDiamondTate
      rw [hDiamond]
    have hf := (mem_diamondFixedTateSubmodule N H p k _).mp (eN x).property v
    rw [hDv] at hf
    change oneDiamondTate M p k d (P (eN x : V₁[N])) = P (eN x : V₁[N])
    rw [← oneDegeneracyTate_diamond N M t p k h d hd i, hf]
  let D := eM.symm.toLinearMap.comp (((P.comp
    (diamondFixedTateSubmodule N H p k).subtype).comp eN.toLinearMap).codRestrict _ hP)
  have hD (x : VΔ[N, H]) : (eM (D x) : V₁[M]) = P (eN x : V₁[N]) := by
    simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.codRestrict_apply, Submodule.subtype_apply]
  have hinj : Function.Injective (fun y : VΔ[M, K] => (eM y : V₁[M])) :=
    Subtype.val_injective.comp eM.injective
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y heq
    apply eN.injective
    apply Subtype.ext
    apply oneDegeneracyTate_injective N M t p k h i
    rw [← hD x, ← hD y, heq]
  · intro x
    rw [← heM, ← heN]
    exact hD x
  · intro s x
    apply hinj
    dsimp only
    rw [← hgM, hD, hD, ← hgN, oneDegeneracyTate_galois]
  · intro q hq hqp x
    have hqN : ¬ (q : ℕ) ∣ N := fun hq' => hq (hq'.trans hNM)
    apply hinj
    dsimp only
    rw [← htM q hq, hD, hD, ← htN q hqN, oneDegeneracyTate_hecke N M t p k h q hq hqp]
  · intro d hd x
    apply hinj
    dsimp only
    rw [← hdM d hd, hD, hD, ← hdN d (hd.coprime_dvd_right hNM),
      oneDegeneracyTate_diamond N M t p k h d hd]

end Intermediate

#print axioms oneDegeneracyTate_galois
#print axioms oneDegeneracyTate_injective
#print axioms oneDegeneracyTate_diamond
#print axioms oneDegeneracyTate_hecke
#print axioms exists_intermediateDegeneracyTate

end
end Paper60.OggPort
