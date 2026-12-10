import CheckIntermediateJacobianHeckePullback
import CheckTatePeriodLattice

set_option autoImplicit false

/-! Pullback identifies the intermediate Jacobian Tate module after coefficient
extension with the diamond invariants in the actual level-one-marked Jacobian. -/

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggJacobianAudit
open Paper60.OggHecke.PeriodTate
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

section BaseChange

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]

private def tateAddHom (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    (A →+ B) →+ (TateModule p A →ₗ[ℤ_[p]] TateModule p B) where
  toFun := tateMap p
  map_zero' := LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl)

/-- Apply an additive Jacobian map to each Tate coordinate and extend coefficients. -/
def baseChangedTateMap {A B : Type} [AddCommGroup A] [AddCommGroup B] :
    (A →+ B) →+ (k ⊗[ℤ_[p]] TateModule p A →ₗ[k] k ⊗[ℤ_[p]] TateModule p B) :=
  (LinearMap.baseChangeHom ℤ_[p] k (TateModule p A) (TateModule p B)).toAddMonoidHom.comp
    (tateAddHom p A B)

private theorem baseChangedTateMap_comp {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C) :
    baseChangedTateMap p k (g.comp f) = (baseChangedTateMap p k g).comp (baseChangedTateMap p k f) := by
  change (tateMap p (g.comp f)).baseChange k = (tateMap p g).baseChange k ∘ₗ (tateMap p f).baseChange k
  rw [← LinearMap.baseChange_comp]
  congr 1

private theorem baseChangedTateMap_id {A : Type} [AddCommGroup A] :
    baseChangedTateMap p k (AddMonoidHom.id A) = LinearMap.id := by
  change (tateMap p (AddMonoidHom.id A)).baseChange k = LinearMap.id
  rw [show tateMap p (AddMonoidHom.id A) = LinearMap.id from
    LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl), LinearMap.baseChange_id]

/-- An intertwining identity for additive maps gives the same identity on the
coefficient-extended Tate modules. -/
theorem baseChangedTateMap_intertwines {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (s : A →+ A) (t : B →+ B) (h : ∀ a, f (s a) = t (f a))
    (x : k ⊗[ℤ_[p]] TateModule p A) :
    baseChangedTateMap p k f (baseChangedTateMap p k s x) =
      baseChangedTateMap p k t (baseChangedTateMap p k f x) := by
  have he := congrArg (baseChangedTateMap p k) (AddMonoidHom.ext h : f.comp s = t.comp f)
  rw [baseChangedTateMap_comp, baseChangedTateMap_comp] at he
  exact LinearMap.congr_fun he x

end BaseChange

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]

local notation "W₁" => k ⊗[ℤ_[p]] TateModule p (JOne M)
local notation "WΔ" => k ⊗[ℤ_[p]] TateModule p (JH M H)

/-- The arithmetic diamond on the coefficient-extended `X_1(M)` Tate module. -/
def oneDiamondTate (d : ℕ) : Module.End k W₁ :=
  baseChangedTateMap p k (diamondOneBar M d).toAddMonoidHom

/-- The simultaneous fixed submodule for the diamond labels in `H`. -/
def diamondFixedTateSubmodule : Submodule k W₁ :=
  ⨅ h : H, LinearMap.ker (oneDiamondTate M p k (diamondRepresentative M h) - 1)

omit [NeZero M] in
theorem mem_diamondFixedTateSubmodule (y : W₁) :
    y ∈ diamondFixedTateSubmodule M H p k ↔
      ∀ h : H, oneDiamondTate M p k (diamondRepresentative M h) y = y := by
  simp only [diamondFixedTateSubmodule, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]

/-- The level-`X_1` arithmetic Galois action after coefficient extension. -/
abbrev oneGaloisTate (s : Gal) : Module.End k W₁ :=
  (TateModule.rep p (JOne M) Gal s).baseChange k

local instance geometricPrincipalDivisorsForTate :
    HasPrincipalDivisors ℚbar (x1FunctionFieldBar M) :=
  (isCurveOver_laurentBaseChange_qExpFunctionFieldC_gamma1 ℚbar M).toHasPrincipalDivisors

variable [CharZero k]

/-- Pullback along `X_1(M) → X_H(M)` realizes the intermediate Jacobian Tate
module as the diamond fixed submodule of the actual `J_1(M)` Tate module.
The identification is Galois equivariant and uses the canonical field inclusion. -/
theorem exists_intermediateTateEquiv_diamondFixed :
    ∃ (pull : JH M H →+ JOne M) (e : WΔ ≃ₗ[k] diamondFixedTateSubmodule M H p k),
      (∀ (hint : (intermediateInclusion M H).toRingHom.IsIntegral)
          (hFI : FundamentalIdentityAlong ℚbar (intermediateInclusion M H) hint) (x : JH M H),
        pull x = Pic0.pullbackAlongHom (intermediateInclusion M H) hint hFI x) ∧
      (∀ x : WΔ, (e x : W₁) = baseChangedTateMap p k pull x) ∧
      ∀ (s : Gal) (x : WΔ),
        oneGaloisTate M p k s (e x : W₁) = (e ((JH.tateGaloisRep M H p s).baseChange k x) : W₁) := by
  classical
  let S := diamondRepresentativeFinset M H
  obtain ⟨hS, hSH, hHS⟩ := diamondRepresentativeFinset_spec M H
  obtain ⟨pull, push, c, m, hc, hm, hcard, hpull, _, hg, _, hcomp, hfix, havg⟩ :=
    JH.exists_pullback_pushforward_jOne_galois_and_comp_eq_nsmul_and_sum_diamondOneBar_eq
      M H (heckeDiamondInputsAll M) (intermediateInclusion M H)
      (coe_inclusionBar ℚbar (xHFunctionFieldC_le_x1 ℚ M H)) S hS hSH hHS
  let P := baseChangedTateMap p k pull
  let Q := baseChangedTateMap p k push
  have hComp : Q.comp P = c • LinearMap.id := by
    rw [← baseChangedTateMap_comp,
      show push.comp pull = c • AddMonoidHom.id (JH M H) from AddMonoidHom.ext hcomp,
      map_nsmul, baseChangedTateMap_id]
  have hP : ∀ x : WΔ, P x ∈ diamondFixedTateSubmodule M H p k := by
    intro x
    apply (mem_diamondFixedTateSubmodule M H p k _).mpr
    intro h
    have hmap : (diamondOneBar M (diamondRepresentative M h)).toAddMonoidHom.comp pull = pull :=
      AddMonoidHom.ext (hfix _ (diamondRepresentative_mem M H h))
    change ((oneDiamondTate M p k (diamondRepresentative M h)).comp P) x = P x
    unfold oneDiamondTate P
    rw [← baseChangedTateMap_comp, hmap]
  have havg' : (∑ d ∈ S, oneDiamondTate M p k d) = m • P.comp Q := by
    have hPic : (∑ d ∈ S, (diamondOneBar M d).toAddMonoidHom) = m • pull.comp push := by
      apply AddMonoidHom.ext
      intro y
      simpa only [AddMonoidHom.finsetSum_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.comp_apply,
        LinearMap.toAddMonoidHom_coe] using havg y
    have h := congrArg (baseChangedTateMap p k) hPic
    rw [map_sum, map_nsmul, baseChangedTateMap_comp] at h
    exact h
  let e := P.codRestrict _ hP
  have hinj : Function.Injective e := by
    intro x y he
    have hxy : P x = P y := congrArg Subtype.val he
    have hQ := congrArg Q hxy
    change (Q.comp P) x = (Q.comp P) y at hQ
    have heq : (c : k) • x = (c : k) • y := by
      simpa only [hComp, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul] using hQ
    have hc₀ : (c : k) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have h := congrArg (fun z : WΔ => (c : k)⁻¹ • z) heq
    simpa only [← mul_smul, inv_mul_cancel₀ hc₀, one_smul] using h
  have hsurj : Function.Surjective e := by
    intro y
    have hsmul : (S.card : k) • (y : W₁) = (m : k) • P (Q y) := by
      have hy := (mem_diamondFixedTateSubmodule M H p k _).mp y.property
      have h := LinearMap.congr_fun havg' (y : W₁)
      have hsum : (∑ d ∈ S, oneDiamondTate M p k d (y : W₁)) = ∑ _d ∈ S, (y : W₁) := by
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hd
        exact hy v
      rw [LinearMap.sum_apply, hsum] at h
      simpa only [Finset.sum_const, LinearMap.smul_apply, LinearMap.comp_apply,
        Nat.cast_smul_eq_nsmul] using h
    have hcard₀ : (S.card : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hcard ▸ (Nat.mul_pos hc hm).ne')
    refine ⟨((S.card : k)⁻¹ * (m : k)) • Q y, Subtype.ext ?_⟩
    change P (((S.card : k)⁻¹ * (m : k)) • Q y) = (y : W₁)
    rw [map_smul, mul_smul, ← hsmul, ← mul_smul, inv_mul_cancel₀ hcard₀, one_smul]
  refine ⟨pull, LinearEquiv.ofBijective e ⟨hinj, hsurj⟩, hpull, fun _ => rfl, ?_⟩
  intro s x
  exact (baseChangedTateMap_intertwines p k pull (DistribSMul.toAddMonoidHom (JH M H) s)
    (DistribSMul.toAddMonoidHom (JOne M) s) (hg s) x).symm

/-- Good-prime arithmetic Hecke operators after extending Tate coefficients. -/
def oneHeckeTate (ℓ : Nat.Primes) : Module.End k W₁ :=
  baseChangedTateMap p k (heckeOperatorOneBar M ℓ).toAddMonoidHom

def intermediateHeckeTate (ℓ : Nat.Primes) : Module.End k WΔ :=
  haveI : NeZero ℓ.val := ⟨ℓ.prop.ne_zero⟩
  baseChangedTateMap p k (heckeOperatorHAlong ℚbar M H ℓ.val)

def intermediateDiamondTate (d : (ZMod M)ˣ) : Module.End k WΔ :=
  baseChangedTateMap p k (diamondHBar M H d)

/-- The canonical pullback identifies the intermediate Tate module with the
`H`-fixed space, compatibly with Galois, good-prime Hecke, and diamonds. -/
theorem exists_intermediateTateEquiv_diamondFixed_operators :
    ∃ e : WΔ ≃ₗ[k] diamondFixedTateSubmodule M H p k,
      (∀ x : WΔ, (e x : W₁) = baseChangedTateMap p k (intermediatePullback M H) x) ∧
      (∀ (s : Gal) (x : WΔ),
        oneGaloisTate M p k s (e x : W₁) = (e ((JH.tateGaloisRep M H p s).baseChange k x) : W₁)) ∧
      (∀ (ℓ : Nat.Primes), ¬ ℓ.val ∣ M → ∀ x : WΔ,
        oneHeckeTate M p k ℓ (e x : W₁) = (e (intermediateHeckeTate M H p k ℓ x) : W₁)) ∧
      ∀ (d : ℕ) (hd : d.Coprime M) (x : WΔ),
        oneDiamondTate M p k d (e x : W₁) =
          (e (intermediateDiamondTate M H p k (ZMod.unitOfCoprime d hd) x) : W₁) := by
  obtain ⟨pull, e, hpull, he, hg⟩ := exists_intermediateTateEquiv_diamondFixed M H p k
  have hcanonical : pull = intermediatePullback M H :=
    AddMonoidHom.ext (hpull _ _)
  have he' (x : WΔ) : (e x : W₁) = baseChangedTateMap p k (intermediatePullback M H) x := by
    rw [he, hcanonical]
  obtain ⟨ht, hd⟩ := intermediatePullback_hecke_and_diamond M H
  refine ⟨e, he', hg, ?_, ?_⟩
  · intro ℓ hℓ x
    rw [he', he']
    exact (baseChangedTateMap_intertwines p k (intermediatePullback M H) _ _
      (ht ℓ.val ℓ.prop hℓ) x).symm
  · intro d hc x
    rw [he', he']
    exact (baseChangedTateMap_intertwines p k (intermediatePullback M H) _ _
      (hd d hc) x).symm

#print axioms exists_intermediateTateEquiv_diamondFixed
#print axioms exists_intermediateTateEquiv_diamondFixed_operators

end
end Paper60.OggPort
