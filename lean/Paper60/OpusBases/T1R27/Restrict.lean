import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Restriction to the fixed field of a normal subgroup

If `O` is a finite normal subgroup of `Aut_ℂ(K)`, every automorphism of `K` preserves the fixed
field `K^O`, and by Artin's theorem the automorphisms acting trivially on `K^O` are exactly the
elements of `O`. Hence `|Aut_ℂ(K)| ≤ |O| · |Aut_ℂ(K^O)|` (`card_le_of_normal`). -/

namespace Paper60.OpusBases.T1R27

noncomputable section

variable {K : Type*} [Field K] [Algebra ℂ K]

/-- **Artin**: an automorphism fixing the fixed field of a finite group lies in the group. -/
theorem mem_of_fixes (O : Subgroup (K ≃ₐ[ℂ] K)) [Finite O] (φ : K ≃ₐ[ℂ] K)
    (hφ : ∀ x ∈ IntermediateField.fixedField O, φ x = x) : φ ∈ O := by
  let φ' : K →ₐ[FixedPoints.subfield O K] K :=
    { φ.toRingHom with
      commutes' := fun r ↦ by
        change φ r.1 = r.1
        apply hφ
        rw [IntermediateField.mem_fixedField_iff]
        intro o ho
        exact r.2 ⟨o, ho⟩ }
  obtain ⟨o, ho⟩ := (FixedPoints.toAlgHom_bijective O K).2 φ'
  have he : (o : K ≃ₐ[ℂ] K) = φ := by
    ext x
    exact congrArg (fun f : K →ₐ[FixedPoints.subfield O K] K ↦ f x) ho
  rw [← he]
  exact o.2

/-- Every automorphism preserves the fixed field of a normal subgroup. -/
theorem apply_mem_fixedField (O : Subgroup (K ≃ₐ[ℂ] K)) [hO : O.Normal] (σ : K ≃ₐ[ℂ] K)
    {x : K} (hx : x ∈ IntermediateField.fixedField O) :
    σ x ∈ IntermediateField.fixedField O := by
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro o ho
  have h1 : σ⁻¹ * o * σ ∈ O := by simpa using hO.conj_mem o ho σ⁻¹
  have h2 := hx _ h1
  have h3 := congrArg σ h2
  simpa [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ σ⁻¹] using h3

/-- The restriction of an automorphism to the fixed field of a normal subgroup. -/
def restrictFixed (O : Subgroup (K ≃ₐ[ℂ] K)) [O.Normal] (σ : K ≃ₐ[ℂ] K) :
    IntermediateField.fixedField O ≃ₐ[ℂ] IntermediateField.fixedField O where
  toFun x := ⟨σ x, apply_mem_fixedField O σ x.2⟩
  invFun x := ⟨σ⁻¹ x, apply_mem_fixedField O σ⁻¹ x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

/-- **The restriction bound** `|Aut_ℂ(K)| ≤ |O| · |Aut_ℂ(K^O)|`. -/
theorem card_le_of_normal [Finite (K ≃ₐ[ℂ] K)] (O : Subgroup (K ≃ₐ[ℂ] K)) [O.Normal]
    [Finite (IntermediateField.fixedField O ≃ₐ[ℂ] IntermediateField.fixedField O)] :
    Nat.card (K ≃ₐ[ℂ] K) ≤
      Nat.card O * Nat.card (IntermediateField.fixedField O ≃ₐ[ℂ] IntermediateField.fixedField O) := by
  classical
  let F := IntermediateField.fixedField O
  let r := restrictFixed O
  have hfib : ∀ σ τ : K ≃ₐ[ℂ] K, r σ = r τ → τ⁻¹ * σ ∈ O := by
    intro σ τ h
    apply mem_of_fixes
    intro x hx
    have := congrArg (fun f : F ≃ₐ[ℂ] F ↦ (f ⟨x, hx⟩ : K)) h
    simp only [r, restrictFixed, AlgEquiv.coe_mk, Equiv.coe_fn_mk] at this
    rw [AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have : Nonempty (K ≃ₐ[ℂ] K) := ⟨1⟩
  let rep : (F ≃ₐ[ℂ] F) → (K ≃ₐ[ℂ] K) := Function.invFun r
  have hrep : ∀ σ, r (rep (r σ)) = r σ := fun σ ↦ Function.invFun_eq ⟨σ, rfl⟩
  let κ : (K ≃ₐ[ℂ] K) → O × (F ≃ₐ[ℂ] F) := fun σ ↦
    (⟨(rep (r σ))⁻¹ * σ, hfib _ _ (hrep σ).symm⟩, r σ)
  have hκ : Function.Injective κ := by
    intro σ σ' h
    simp only [κ, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact mul_left_cancel h1
  calc Nat.card (K ≃ₐ[ℂ] K) ≤ Nat.card (O × (F ≃ₐ[ℂ] F)) := Nat.card_le_card_of_injective κ hκ
    _ = Nat.card O * Nat.card (F ≃ₐ[ℂ] F) := Nat.card_prod _ _

end

end Paper60.OpusBases.T1R27
