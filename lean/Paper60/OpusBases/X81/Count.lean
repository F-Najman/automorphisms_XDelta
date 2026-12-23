import Paper60.OpusBases.Branch
import Paper60.OpusBases.X81.Cubic

/-! # Counting automorphisms through Möbius maps of a degree-three subfield

Let `t` be transcendental in a field `F` over `ℂ`, and `R` a list of distinct complex numbers.
If every automorphism `σ` acts on `t` by a Möbius map permuting `R`, and at most three
automorphisms fix `ℂ(t)`, then `#Aut F ≤ 3 · #(Möbius permutations of R)`
(`card_le_of_mobius`). Two automorphisms inducing the same permutation of `R` agree on `t`
(`Branch.mobiusOf_eq_of_three`), so they differ by an element of the fixing subgroup of `ℂ(t)`.
This is `Branch.card_algEquiv_le` with the hyperelliptic involution replaced by the fixing subgroup
of order at most three. -/

namespace Paper60.OpusBases.X81

open Polynomial Paper60.OpusFour.Mobius
open X13ModelWork.SexticExtension (ratFuncEmb)
open scoped IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- **The automorphism bound from a Möbius action on `t`.** -/
theorem card_le_of_mobius [Finite (F ≃ₐ[ℂ] F)] (t : F) (ht : Transcendental ℂ t) (R : List ℂ)
    (hR : R.Nodup) (h3 : 3 ≤ R.length)
    (hmob : ∀ σ : F ≃ₐ[ℂ] F, ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      σ t = ratFuncEmb t ht (RatFunc.mobiusOf a b c d) ∧
      (∀ z ∈ R, c * z + d ≠ 0) ∧ (∀ z ∈ R, mob a b c d z ∈ R))
    (hfix : Nat.card ℂ⟮t⟯.fixingSubgroup ≤ 3) :
    Nat.card (F ≃ₐ[ℂ] F) ≤ 3 * (images R).ncard := by
  classical
  choose a b c d hdet hσ hfin hmaps using hmob
  let mo : (F ≃ₐ[ℂ] F) → MobOn R := fun σ ↦ ⟨a σ, b σ, c σ, d σ, hdet σ, hfin σ, hmaps σ⟩
  let Φ : (F ≃ₐ[ℂ] F) → images R := fun σ ↦
    ⟨R.map (mob (a σ) (b σ) (c σ) (d σ)), mo σ, rfl⟩
  obtain ⟨z₁, z₂, z₃, rest, rfl⟩ : ∃ z₁ z₂ z₃ rest, R = z₁ :: z₂ :: z₃ :: rest := by
    rcases R with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, rest⟩⟩⟩ <;> simp at h3 ⊢
  have hzR : ∀ i : Fin 3, ![z₁, z₂, z₃] i ∈ z₁ :: z₂ :: z₃ :: rest := by
    intro i; fin_cases i <;> simp
  have hzi : Function.Injective ![z₁, z₂, z₃] := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hR
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hfib : ∀ σ τ, Φ σ = Φ τ → σ t = τ t := by
    intro σ τ h
    have hl := congrArg Subtype.val h
    simp only [Φ, List.map_inj_left] at hl
    rw [hσ σ, hσ τ, Branch.mobiusOf_eq_of_three (hdet σ) (hdet τ) _ hzi
      (fun i ↦ (mo σ).fin _ (hzR i)) (fun i ↦ (mo τ).fin _ (hzR i)) (fun i ↦ hl _ (hzR i))]
  have hfixσ : ∀ σ τ : F ≃ₐ[ℂ] F, σ t = τ t → τ⁻¹ * σ ∈ ℂ⟮t⟯.fixingSubgroup := by
    intro σ τ h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have hext : ((τ⁻¹ * σ : F ≃ₐ[ℂ] F) : F →ₐ[ℂ] F).comp ℂ⟮t⟯.val = ℂ⟮t⟯.val := by
      apply IntermediateField.algHom_ext_of_eq_adjoin (hS := rfl)
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      simp [AlgEquiv.mul_apply, h]
    intro z hz
    exact congrArg (fun φ : ℂ⟮t⟯ →ₐ[ℂ] F ↦ φ ⟨z, hz⟩) hext
  let rep : images (z₁ :: z₂ :: z₃ :: rest) → (F ≃ₐ[ℂ] F) := Function.invFun Φ
  have hrep : ∀ σ, Φ (rep (Φ σ)) = Φ σ := fun σ ↦ Function.invFun_eq ⟨σ, rfl⟩
  let ι : (F ≃ₐ[ℂ] F) → images (z₁ :: z₂ :: z₃ :: rest) × ℂ⟮t⟯.fixingSubgroup := fun σ ↦
    (Φ σ, ⟨(rep (Φ σ))⁻¹ * σ, hfixσ σ (rep (Φ σ)) (hfib _ _ (hrep σ)).symm⟩)
  have hι : Function.Injective ι := by
    intro σ σ' h
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact mul_left_cancel h2
  have : Finite (images (z₁ :: z₂ :: z₃ :: rest)) := (Branch.images_finite _ hR).to_subtype
  calc Nat.card (F ≃ₐ[ℂ] F) ≤ Nat.card (images (z₁ :: z₂ :: z₃ :: rest) × ℂ⟮t⟯.fixingSubgroup) :=
        Nat.card_le_card_of_injective ι hι
    _ = (images (z₁ :: z₂ :: z₃ :: rest)).ncard * Nat.card ℂ⟮t⟯.fixingSubgroup := by
        rw [Nat.card_prod]
        rfl
    _ ≤ (images (z₁ :: z₂ :: z₃ :: rest)).ncard * 3 := Nat.mul_le_mul_left _ hfix
    _ = 3 * (images (z₁ :: z₂ :: z₃ :: rest)).ncard := mul_comm _ _

end

end Paper60.OpusBases.X81

#print axioms Paper60.OpusBases.X81.card_le_of_mobius
