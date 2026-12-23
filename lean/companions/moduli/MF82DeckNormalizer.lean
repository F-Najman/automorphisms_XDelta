import MF82Deck
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
namespace Paper60.Forget.Deck
open ModularCurve Paper60.OggPort
/-! Descent of Fourier-field automorphisms along a forgetful inclusion. -/

noncomputable section
local notation "Qbar" => AlgebraicClosure ℚ
local notation "L" n:max d:max => ↥(xHFunctionFieldBar n d)
variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
section Restrict
set_option maxHeartbeats 150000

variable (h : Δ ≤ Δ')
local notation "A" d:max => (L N d ≃ₐ[Qbar] L N d)
local notation "H" => group N Δ Δ'
local notation "NH" => Subgroup.normalizer (↑(group N Δ Δ') : Set (A Δ))
local notation "f" => fourierForget N h
local notation "K" => (fourierForget N h).fieldRange

private theorem mapsTo_of_mem_normalizer {a : A Δ} (ha : a ∈ NH) :
    Set.MapsTo a (K : Set (L N Δ)) K := by
  intro x hx
  change x ∈ K at hx
  change a x ∈ K
  rw [← fixedField_eq h, IntermediateField.mem_fixedField_iff] at hx ⊢
  intro g hg
  have hh : a⁻¹ * g * a ∈ H := by
    have := (Subgroup.mem_normalizer_iff.mp ((NH).inv_mem ha) g).mp hg
    simpa only [inv_inv] using this
  have he := congrArg (fun y : L N Δ => a y) (hx _ hh)
  simpa only [AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.apply_symm_apply] using he

theorem map_fieldRange_eq_of_mem_normalizer {a : A Δ} (ha : a ∈ NH) :
    (K).map a.toAlgHom = K := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact mapsTo_of_mem_normalizer h ha hy
  · intro hx
    refine ⟨a.symm x, mapsTo_of_mem_normalizer h ((NH).inv_mem ha) hx, ?_⟩
    exact a.apply_symm_apply x

/-- An automorphism normalizing the deck group restricts to the base Fourier field. -/
def restrictAut (a : NH) : A Δ' :=
  let e := AlgEquiv.ofInjective f (f).injective
  e.trans (((K).equivMap a.val.toAlgHom).trans
    ((IntermediateField.equivOfEq (map_fieldRange_eq_of_mem_normalizer h a.property)).trans e.symm))

theorem restrictAut_apply (a : NH) (x : L N Δ') :
    a.val (f x) = f (restrictAut h a x) := by
  let e := AlgEquiv.ofInjective f (f).injective
  let y := IntermediateField.equivOfEq (map_fieldRange_eq_of_mem_normalizer h a.property)
    ((K).equivMap a.val.toAlgHom (e x))
  exact congrArg Subtype.val (e.apply_symm_apply y).symm

omit [NeZero N] in
private theorem inverse_square {a : A Δ} {b : A Δ'} (hab : ∀ x, a (f x) = f (b x)) :
    ∀ x, a.symm (f x) = f (b.symm x) := by
  intro x
  apply a.injective
  rw [AlgEquiv.apply_symm_apply, hab, AlgEquiv.apply_symm_apply]

private theorem conjugate_mem_of_square {a : A Δ} {b : A Δ'} (hab : ∀ x, a (f x) = f (b x))
    {g : A Δ} (hg : g ∈ H) : a * g * a⁻¹ ∈ H := by
  rw [← fixingSubgroup_eq h, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  rintro _ ⟨x,rfl⟩
  change a (g (a.symm (f x))) = f x
  have hfix : g (f (b.symm x)) = f (b.symm x) := hg _ ⟨_,rfl⟩
  rw [inverse_square h hab, hfix, hab, AlgEquiv.apply_symm_apply]

/-- An automorphism descends along the Fourier inclusion exactly when it normalizes the deck group. -/
theorem mem_normalizer_iff_existsUnique (a : A Δ) :
    a ∈ NH ↔ ∃! b : A Δ', ∀ x, a (f x) = f (b x) := by
  constructor
  · intro ha
    refine ⟨restrictAut h ⟨a,ha⟩, restrictAut_apply h ⟨a,ha⟩, ?_⟩
    intro b hb
    apply AlgEquiv.ext
    intro x
    apply (f).injective
    exact (hb x).symm.trans (restrictAut_apply h ⟨a,ha⟩ x)
  · rintro ⟨b,hab,-⟩
    rw [Subgroup.mem_normalizer_iff]
    intro g
    refine ⟨conjugate_mem_of_square h hab, fun hg => ?_⟩
    have he := conjugate_mem_of_square h (inverse_square h hab) hg
    change a⁻¹ * (a * g * a⁻¹) * (a⁻¹)⁻¹ ∈ H at he
    simpa only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using he

end Restrict

#print axioms mem_normalizer_iff_existsUnique

end
end Paper60.Forget.Deck
