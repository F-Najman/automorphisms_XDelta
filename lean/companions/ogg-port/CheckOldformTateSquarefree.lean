import CheckOldformTateEmbeddings
import CheckOldformDegeneracyIndependenceSquarefree

/-! The divisor-indexed geometric pullbacks give the entire exact oldform
block when the level ratio is squarefree and coprime to the primitive level. -/

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke Paper60.OggJacobianAudit
open scoped TensorProduct

noncomputable section

private theorem exists_equivariantDegeneracySum
    {k G J U W : Type} [Field k] [Monoid G] [Fintype J] [DecidableEq J]
    [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {ρ₀ : Representation k G U} {ρ : Representation k G W}
    (D : J → Representation.IntertwiningMap ρ₀ ρ)
    (hF : Function.Injective
      ((∑ d : J, (D d).toLinearMap.comp (LinearMap.proj d)) : (J → U) →ₗ[k] W))
    (hdim : Module.finrank k (J → U) = Module.finrank k W) :
    ∃ e : (J → U) ≃ₗ[k] W,
      (∀ s x, e (fun d => ρ₀ s (x d)) = ρ s (e x)) ∧
        ∀ d x, e (Pi.single d x) = D d x := by
  let F : (J → U) →ₗ[k] W := ∑ d : J, (D d).toLinearMap.comp (LinearMap.proj d)
  let e := LinearEquiv.ofInjectiveOfFinrankEq F hF hdim
  have he (x : J → U) : e x = F x :=
    LinearMap.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq F hF hdim) x
  refine ⟨e, ?_, ?_⟩
  · intro s x
    rw [he, he]
    simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Representation.IntertwiningMap.toLinearMap_apply, map_sum,
      Representation.IntertwiningMap.isIntertwining]
  · intro d x
    rw [he]
    simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Representation.IntertwiningMap.toLinearMap_apply]
    rw [Finset.sum_eq_single d]
    · rw [Pi.single_eq_same]
    · intro b _ hbd
      rw [Pi.single_eq_of_ne hbd, map_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim

variable {M L : ℕ} [NeZero M] [NeZero L]
variable (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

variable (hL : L ∣ M) {ε : DirichletCharacter ℂ L} {g : CuspForm (CongruenceSubgroup.Gamma1 L) 2}
variable (hg : CuspForm.IsPrimitiveForm ε g) (hS : S.Finite)
variable (htriv : ∀ u : (ZMod M)ˣ, u ∈ H →
  DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1)
variable (ϕ : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (primitivePacket M S hL ε g)).range →+* k)

local notation "H₀" => H.map (ZMod.unitsMap hL)
local notation "S₀" => oldformLowerOmissions M S
local notation "a₀" => oldformLowerEigencharacter H S p k hL hg hS htriv ϕ
local notation "a" => intermediateTateEigencharacter_of_primitivePacket M H S p k hS hL hg htriv ϕ
local notation "Lower" => heckeEigenspace (intermediateGoodTateOperator L H₀ S₀ p k) (Subtype.val a₀)
local notation "Upper" => heckeEigenspace (intermediateGoodTateOperator M H S p k) (Subtype.val a)
local notation "I" => {d : ℕ // d ∈ Nat.divisors (M / L)}
local notation "LowerRep" => intermediateTateEigenrepresentation L H₀ S₀ p k a₀
local notation "UpperRep" => intermediateTateEigenrepresentation M H S p k a

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Each divisor of a squarefree coprime level ratio gives one geometric copy
of the rank-two primitive block, with the original Galois action. -/
theorem exists_squarefree_intermediateOldformDegeneracyEquiv (hpS : p ∈ S)
    (hs : Squarefree (M / L)) (hc : L.Coprime (M / L)) :
    ∃ e : (I → Lower) ≃ₗ[k] Upper,
      (∀ s x, e (fun d => LowerRep s (x d)) = UpperRep s (e x)) ∧
      ∀ (d : I) (x : Lower),
        baseChangedTateMap p k (intermediatePullback M H) (e (Pi.single d x)).val =
          oneDivisorDegeneracyTate p k L M (M / L) d
            (baseChangedTateMap p k (intermediatePullback L H₀) x.val) := by
  classical
  have hM : M = L * (M / L) := (Nat.mul_div_cancel' hL).symm
  have hex (d : I) :
      ∃ F : Representation.IntertwiningMap LowerRep UpperRep,
        ∀ x : Lower, baseChangedTateMap p k (intermediatePullback M H) (F x).val =
          oneDivisorDegeneracyTate p k L M (M / L) d
            (baseChangedTateMap p k (intermediatePullback L H₀) x.val) := by
    let : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
    have hd := (Nat.mul_dvd_mul (dvd_refl L) (Nat.dvd_of_mem_divisors d.property)).trans
      (dvd_of_eq hM.symm)
    obtain ⟨F, _, hF⟩ := exists_intermediateOldformDegeneracyIntertwiner_over_pullback
      H S p k hd hg hS htriv ϕ hpS 1
    exact ⟨F, hF⟩
  choose D hD using hex
  let lower := (baseChangedTateMap p k (intermediatePullback L H₀)).comp
    (Submodule.subtype (p := Lower))
  let upper := (baseChangedTateMap p k (intermediatePullback M H)).comp
    (Submodule.subtype (p := Upper))
  have hlower : Function.Injective lower := by
    obtain ⟨e, he, _, _, _⟩ := exists_intermediateTateEquiv_diamondFixed_operators L H₀ p k
    intro x y heq
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    rw [he, he]
    exact heq
  let F : (I → Lower) →ₗ[k] Upper := ∑ d : I, (D d).toLinearMap.comp (LinearMap.proj d)
  have hF : Function.Injective F := by
    exact divisorDegeneracyCoproduct_injective_of_squarefree p k L (M / L) M
      hM hs hc (U := Lower) (W := Upper) lower hlower upper (fun d => (D d).toLinearMap) hD
  let : Module.Finite ℤ_[p] (TateModule p (JH L H₀)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH L p H₀).1
  let : Module.Finite ℤ_[p] (TateModule p (JH M H)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
  let : FiniteDimensional k Upper := inferInstance
  have hdim : Module.finrank k (I → Lower) = Module.finrank k Upper := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe,
      oldformLowerEigencharacter_finrank H S p k hL hg hS htriv ϕ]
    exact (mul_comm _ _).trans
      (finrank_intermediateTateEigenspace_of_primitivePacket M H S p k hS hL hg htriv ϕ).symm
  let : AddCommGroup Lower := Submodule.addCommGroup _
  let : AddCommGroup Upper := Submodule.addCommGroup _
  let : DecidableEq I := Subtype.instDecidableEq
  have hsum : ∃ e : (I → Lower) ≃ₗ[k] Upper,
      (∀ s x, e (fun d => LowerRep s (x d)) = UpperRep s (e x)) ∧
        ∀ d x, e (Pi.single d x) = D d x := by
    exact @exists_equivariantDegeneracySum k (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      I Lower Upper _ _ _ _ _ _ _ _ ‹FiniteDimensional k Upper› LowerRep UpperRep D hF hdim
  obtain ⟨e, hG, he⟩ := hsum
  refine ⟨e, hG, fun d x => ?_⟩
  rw [he, hD]

#print axioms exists_squarefree_intermediateOldformDegeneracyEquiv

end
end Paper60.OggPort
