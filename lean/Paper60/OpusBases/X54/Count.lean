import Paper60.OpusBases.Branch
import Paper60.OpusBases.X54.Cyclic

/-! # Counting automorphisms preserving a ruling

* `card_mobius_le`: the automorphisms `σ` acting on a transcendental `w` by a Möbius map that
  permutes a list `R` of distinct numbers number at most `3 · #(Möbius permutations of R)`, if at
  most three automorphisms fix `ℂ(w)`. This is `X81.card_le_of_mobius` restricted to a subset.
* `card_le_two_mul`: if every element of a finite group satisfies `P` or `S`, and `h⁻¹ g`
  satisfies `P` whenever `g` and `h` satisfy `S`, then the group has at most twice as many
  elements as satisfy `P`. -/

namespace Paper60.OpusBases.X54

open Polynomial Paper60.OpusFour.Mobius
open X13ModelWork.SexticExtension (ratFuncEmb)
open scoped IntermediateField

noncomputable section

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- `σ` acts on `w` by a Möbius map permuting `R`. -/
def MobAct (w : F) (hw : Transcendental ℂ w) (R : List ℂ) (σ : F ≃ₐ[ℂ] F) : Prop :=
  ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ σ w = ratFuncEmb w hw (RatFunc.mobiusOf a b c d) ∧
    (∀ z ∈ R, c * z + d ≠ 0) ∧ (∀ z ∈ R, mob a b c d z ∈ R)

theorem card_mobius_le [Finite (F ≃ₐ[ℂ] F)] (w : F) (hw : Transcendental ℂ w) (R : List ℂ)
    (hR : R.Nodup) (h3 : 3 ≤ R.length) (hfix : Nat.card ℂ⟮w⟯.fixingSubgroup ≤ 3) :
    Nat.card {σ : F ≃ₐ[ℂ] F // MobAct w hw R σ} ≤ 3 * (images R).ncard := by
  classical
  let G := {σ : F ≃ₐ[ℂ] F // MobAct w hw R σ}
  have hmob : ∀ σ : G, ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      σ.1 w = ratFuncEmb w hw (RatFunc.mobiusOf a b c d) ∧
      (∀ z ∈ R, c * z + d ≠ 0) ∧ (∀ z ∈ R, mob a b c d z ∈ R) := fun σ ↦ σ.2
  choose a b c d hdet hσ hfin hmaps using hmob
  let mo : G → MobOn R := fun σ ↦ ⟨a σ, b σ, c σ, d σ, hdet σ, hfin σ, hmaps σ⟩
  let Φ : G → images R := fun σ ↦ ⟨R.map (mob (a σ) (b σ) (c σ) (d σ)), mo σ, rfl⟩
  obtain ⟨z₁, z₂, z₃, rest, rfl⟩ : ∃ z₁ z₂ z₃ rest, R = z₁ :: z₂ :: z₃ :: rest := by
    rcases R with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, rest⟩⟩⟩ <;> simp at h3 ⊢
  have hzR : ∀ i : Fin 3, ![z₁, z₂, z₃] i ∈ z₁ :: z₂ :: z₃ :: rest := by
    intro i; fin_cases i <;> simp
  have hzi : Function.Injective ![z₁, z₂, z₃] := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hR
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hfib : ∀ σ τ, Φ σ = Φ τ → σ.1 w = τ.1 w := by
    intro σ τ h
    have hl := congrArg Subtype.val h
    simp only [Φ, List.map_inj_left] at hl
    rw [hσ σ, hσ τ, Branch.mobiusOf_eq_of_three (hdet σ) (hdet τ) _ hzi
      (fun i ↦ (mo σ).fin _ (hzR i)) (fun i ↦ (mo τ).fin _ (hzR i)) (fun i ↦ hl _ (hzR i))]
  have hfixσ : ∀ σ τ : F ≃ₐ[ℂ] F, σ w = τ w → τ⁻¹ * σ ∈ ℂ⟮w⟯.fixingSubgroup := by
    intro σ τ h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have hext : ((τ⁻¹ * σ : F ≃ₐ[ℂ] F) : F →ₐ[ℂ] F).comp ℂ⟮w⟯.val = ℂ⟮w⟯.val := by
      apply IntermediateField.algHom_ext_of_eq_adjoin (hS := rfl)
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      simp [AlgEquiv.mul_apply, h]
    intro z hz
    exact congrArg (fun φ : ℂ⟮w⟯ →ₐ[ℂ] F ↦ φ ⟨z, hz⟩) hext
  by_cases hG : IsEmpty G
  · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  rw [not_isEmpty_iff] at hG
  let rep : images (z₁ :: z₂ :: z₃ :: rest) → G := Function.invFun Φ
  have hrep : ∀ σ, Φ (rep (Φ σ)) = Φ σ := fun σ ↦ Function.invFun_eq ⟨σ, rfl⟩
  let ι : G → images (z₁ :: z₂ :: z₃ :: rest) × ℂ⟮w⟯.fixingSubgroup := fun σ ↦
    (Φ σ, ⟨(rep (Φ σ)).1⁻¹ * σ.1, hfixσ σ.1 (rep (Φ σ)).1 (hfib _ _ (hrep σ)).symm⟩)
  have hι : Function.Injective ι := by
    intro σ σ' h
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Subtype.ext (mul_left_cancel h2)
  have : Finite (images (z₁ :: z₂ :: z₃ :: rest)) := (Branch.images_finite _ hR).to_subtype
  calc Nat.card G ≤ Nat.card (images (z₁ :: z₂ :: z₃ :: rest) × ℂ⟮w⟯.fixingSubgroup) :=
        Nat.card_le_card_of_injective ι hι
    _ = (images (z₁ :: z₂ :: z₃ :: rest)).ncard * Nat.card ℂ⟮w⟯.fixingSubgroup := by
        rw [Nat.card_prod]
        rfl
    _ ≤ (images (z₁ :: z₂ :: z₃ :: rest)).ncard * 3 := Nat.mul_le_mul_left _ hfix
    _ = 3 * (images (z₁ :: z₂ :: z₃ :: rest)).ncard := mul_comm _ _

/-- **Two cosets.** -/
theorem card_le_two_mul {G : Type*} [Group G] [Finite G] (P S : G → Prop)
    (hcover : ∀ g, P g ∨ S g) (hS : ∀ g h, S g → S h → P (h⁻¹ * g)) :
    Nat.card G ≤ 2 * Nat.card {g // P g} := by
  classical
  have hPS : Nat.card {g // S g} ≤ Nat.card {g // P g} := by
    by_cases hne : ∃ h, S h
    · obtain ⟨h, hh⟩ := hne
      exact Nat.card_le_card_of_injective (fun g : {g // S g} ↦ ⟨h⁻¹ * g.1, hS g.1 h g.2 hh⟩)
        (fun g g' e ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val e)))
    · have : IsEmpty {g // S g} := ⟨fun g ↦ hne ⟨g.1, g.2⟩⟩
      rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  have hle : Nat.card G ≤ Nat.card {g // P g} + Nat.card {g // S g} := by
    have := Set.ncard_union_le {g | P g} {g | S g}
    rw [show {g | P g} ∪ {g | S g} = Set.univ from Set.eq_univ_of_forall hcover,
      Set.ncard_univ] at this
    simp only [← Nat.card_coe_set_eq] at this
    exact this
  omega

end

end Paper60.OpusBases.X54

#print axioms Paper60.OpusBases.X54.card_mobius_le
#print axioms Paper60.OpusBases.X54.card_le_two_mul
