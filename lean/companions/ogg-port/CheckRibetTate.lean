import CheckRibetSign
import TauCeti.NumberTheory.Padics.Cardinality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.RibetRestriction CMBridgeWork.IdealCharacters
open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti.Multiquadratic ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable {N D : ℕ} [NeZero N] (hd : Int.IsFundamentalDiscr (-(D : ℤ)))
    [NeZero (-(D : ℤ)).natAbs] (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    (g : Newform N 2) (p : ℕ) [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

/-- The arithmetic Frobenius convention is fixed by the characteristic
polynomial of the weight two form. In particular at an inert prime the
determinant has a minus sign. -/
structure CMFrobenius (ι : ℂ →+* k) (ψ : U →* kˣ) : Prop where
  continuous : Continuous ψ
  sign_unramified : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p →
    ∀ A : ValuationSubring ℚbar, A.LiesOverPrime ℓ →
      A.inertiaSubgroupIn ℚ ≤ U
  unramified : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p →
    ∀ A : ValuationSubring ℚbar, A.LiesOverPrime ℓ →
      ∀ s : U, s.val ∈ A.inertiaSubgroupIn ℚ → ψ s = 1
  split : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p →
    ∀ A : ValuationSubring ℚbar, A.LiesOverPrime ℓ →
      ∀ s : Gal, A.IsFrobeniusAt s ℓ → ∀ (hs : s ∈ U) (t : Gal), t ∉ U →
        ∀ hc : t * s * t⁻¹ ∈ U,
        ι (qCoeff g.toCuspForm ℓ) = (ψ ⟨s,hs⟩ : k) + (ψ ⟨_,hc⟩ : k) ∧
        (ℓ : k) * ι (g.dirichletLift (ℓ : ZMod N)) = (ψ ⟨s,hs⟩ : k) * (ψ ⟨_,hc⟩ : k)
  inert : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ N → ℓ ≠ p →
    ∀ A : ValuationSubring ℚbar, A.LiesOverPrime ℓ →
      ∀ s : Gal, A.IsFrobeniusAt s ℓ → s ∉ U → ∀ hs₂ : s * s ∈ U,
        ι (qCoeff g.toCuspForm ℓ) = 0 ∧
        (ℓ : k) * ι (g.dirichletLift (ℓ : ZMod N)) = -(ψ ⟨_,hs₂⟩ : k)

section Native
variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (S : Set ℕ)
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "E" => fun a : I => heckeEigenspace (intermediateGoodTateOperator M H S p k) a.val

local instance : Module.Finite ℤ_[p] (_root_.TateModule p (JH M H)) :=
  (moduleFinite_and_free_padicInt_tateModule_jH M p H).1
local instance (a : I) : AddCommGroup (E a) := Submodule.addCommGroup _
local instance (a : I) : Module.Free k (E a) := Module.Free.of_divisionRing _ _
local instance (a : I) : Module.Finite k (E a) :=
  Module.Finite.of_injective (E a).subtype Subtype.val_injective

/-- Extract a continuous quadratic-field character from the actual Tate
representation of a CM newform, for every auxiliary prime and embedding. -/
theorem exists_cmFrobenius (hg : CMThetaForms.HasCMBy g D) (ι : ℂ →+* k) :
    ∃ ψ : U →* kˣ, CMFrobenius hd κ g p ι ψ := by
  have hg' := flt_isPrimitiveForm_of_tauceti_newform g
  have htriv : ∀ u : (ZMod N)ˣ, u ∈ (⊥ : Subgroup (ZMod N)ˣ) →
      DirichletCharacter.changeLevel (dvd_refl N) g.dirichletLift (u : ZMod N) = 1 := by
    intro u hu
    rw [Subgroup.mem_bot.mp hu,Units.val_one,map_one]
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
    (primitivePacket N ∅ (dvd_refl N) g.dirichletLift g.toCuspForm)
  let f := ι.comp ev.range.subtype
  obtain ⟨a, _, h₂, _, ha, _, _, hur, _⟩ :=
    exists_classicallyNormalized_primitiveTateQuotient N ∅ ⊥ p k hg' Set.finite_empty htriv f
  have hf := (classicalPrimitiveFrobenius_of_primitiveTateBlock N ⊥ ∅ p hg' Set.finite_empty
    htriv ι a (fun j ↦ ha j) {p} (by simp) (by simp)).2
  let ρ := intermediateTateEigenrepresentation N ⊥ ∅ p k a
  let V := heckeEigenspace (intermediateGoodTateOperator N ⊥ ∅ p k) a.val
  let b := Module.finBasisOfFinrankEq k V h₂
  have hc := continuous_intermediateTateEigenmatrix N ⊥ p k
    (continuous_padicInt_algebraMap_padicAlgCl p) ∅ a b
  have ht : Continuous (fun s : Gal ↦ LinearMap.trace k V (ρ s)) :=
    hc.matrix_trace.congr fun s ↦ (LinearMap.trace_eq_matrix_trace k b (ρ s)).symm
  have hz := vanishesOff_cmSign hd κ g hg ρ ι {p} h₂ ht hf
  obtain ⟨t,ht⟩ := cmSign_surj_neg hd κ (by have := NeZero.ne (-(D : ℤ)).natAbs; simp at this; omega)
  have ho : t ∉ U := by rw [MonoidHom.mem_ker,ht]; decide
  obtain ⟨ψ,hψ⟩ := exists_character h₂ hz ho
  refine ⟨ψ, hψ.continuous b hc, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ hN hp A hA s hs
    by_contra he
    have hzero : LinearMap.trace k V (ρ s) = 0 := hz s he
    have hu : ρ s = 1 := hur ℓ hℓ hN hp A hA s hs
    have hr : Module.finrank k V = 2 := h₂
    rw [hu,LinearMap.trace_one,hr] at hzero
    norm_num at hzero
  · intro ℓ hℓ hN hp A hA s hs
    have hu : ρ s.val = 1 := hur ℓ hℓ hN hp A hA s.val hs
    obtain ⟨v,hv,he⟩ := hψ
    apply Units.ext
    apply smul_left_injective k hv
    dsimp only
    rw [← he,hu,Units.val_one,one_smul]
    rfl
  · intro ℓ hℓ hN hp A hA s hs hmem t' ht' hc'
    obtain ⟨htr,hdet⟩ := trace_det_of_rankTwo_charpoly (ρ s) _ _ h₂
      (hf ℓ hℓ hN (by simpa) A hA s hs)
    rw [← htr,← hdet]
    exact hψ.split h₂ hz ht' ⟨_,hmem⟩ hc'
  · intro ℓ hℓ hN hp A hA s hs hmem hsq
    obtain ⟨htr,hdet⟩ := trace_det_of_rankTwo_charpoly (ρ s) _ _ h₂
      (hf ℓ hℓ hN (by simpa) A hA s hs)
    rw [← htr,← hdet]
    exact hψ.inert h₂ hz hmem hsq

end Native

#print axioms exists_cmFrobenius

/-- The embedding and coefficient comparison can be chosen, including at 2. -/
theorem exists_cmFrobenius_equiv (hg : CMThetaForms.HasCMBy g D) :
    ∃ (ι : ℂ ≃+* k) (ψ : U →* kˣ), CMFrobenius hd κ g p ι.toRingHom ψ := by
  obtain ⟨e⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p k
  exact ⟨e.symm,exists_cmFrobenius hd κ g p hg e.symm.toRingHom⟩

#print axioms exists_cmFrobenius_equiv
end
end Paper60.OggPort
