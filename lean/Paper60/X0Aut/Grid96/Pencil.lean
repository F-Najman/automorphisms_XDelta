import Mathlib

/-! A linear algebra criterion for two pencils. If a and b generate a
function field of degree at least four over E, the (2,2) monomials cannot
span at most three dimensions over E unless one coordinate belongs to E. -/
namespace Paper60.X0Aut.Grid96
open Module
open scoped IntermediateField
section
variable {L : Type*} [Field L] [Algebra ℂ L] {E : IntermediateField ℂ L}
variable {P : Submodule E L}

private theorem stable_span {ι : Type*} {f : ι → L} {a : L}
    (h : ∀ i, a * f i ∈ P) {u : L} (hu : u ∈ Submodule.span E (Set.range f)) :
    a * u ∈ P := by
  induction hu using Submodule.span_induction with
  | mem u hu => obtain ⟨i,rfl⟩ := hu; exact h i
  | zero => rw [mul_zero]; exact P.zero_mem
  | add v w _ _ hv hw => rw [mul_add]; exact P.add_mem hv hw
  | smul b v _ hv => rw [mul_smul_comm]; exact P.smul_mem b hv

private theorem stable_all [FiniteDimensional E P] {a b : L}
    (ht : ℂ⟮a,b⟯ = ⊤)
    (ha : ∀ u ∈ P, a*u ∈ P) (hb : ∀ u ∈ P, b*u ∈ P) (v : L) : ∀ u ∈ P, v*u ∈ P := by
  have hv : v ∈ ℂ⟮a,b⟯ := ht.symm ▸ (show v ∈ (⊤ : IntermediateField ℂ L) from trivial)
  induction hv using IntermediateField.adjoin_induction with
  | mem z hz =>
    rcases (show z = a ∨ z = b by simpa using hz) with rfl|rfl <;> assumption
  | algebraMap c =>
    intro u hu
    exact P.smul_mem (algebraMap ℂ E c) hu
  | add x y _ _ hx hy =>
    intro u hu
    rw [add_mul]
    exact P.add_mem (hx u hu) (hy u hu)
  | mul x y _ _ hx hy =>
    intro u hu
    rw [mul_assoc]
    exact hx _ (hy _ hu)
  | inv x _ hx =>
    intro u hu
    by_cases hz : x = 0
    · simp [hz]
    let m : P →ₗ[E] P := (LinearMap.mulLeft E x).restrict (fun {u} h => hx u h)
    have hi : Function.Injective m := fun z w h => Subtype.ext (mul_left_cancel₀ hz
      (show x * z.val = x * w.val from congrArg Subtype.val h))
    obtain ⟨z,hz'⟩ := LinearMap.surjective_of_injective hi ⟨u,hu⟩
    rw [← show x * z.val = u from congrArg Subtype.val hz', inv_mul_cancel_left₀ hz]
    exact z.property

private theorem pair_span {a k : L} (ha : a ∉ E) (hk : k ≠ 0)
    (h : k*a ∈ P) (hk' : k ∈ P) (hp : finrank E P ≤ 2) [FiniteDimensional E P] :
    Submodule.span E (Set.range ![k*a,k]) = P := by
  have hl : LinearIndependent E ![k*a,k] := by
    refine linearIndependent_fin2.mpr ⟨hk, ?_⟩
    intro c he
    apply ha
    have e : c.val * k = k*a := he
    rw [mul_comm k] at e
    exact (mul_right_cancel₀ hk e : c.val = a) ▸ c.property
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact h
    · exact hk'
  · rw [finrank_span_eq_card hl, Fintype.card_fin]; exact hp

theorem pencil_alternative {a b k : L} (ht : ℂ⟮a,b⟯ = ⊤)
    (hd : 4 ≤ finrank E L) (hk : k ≠ 0)
    (W : Submodule E L) (hw : finrank E W ≤ 3)
    (h : ∀ i j : ℕ, i ≤ 2 → j ≤ 2 → k*a^i*b^j ∈ W) :
    a ∈ E ∨ b ∈ E := by
  have := Module.finite_of_finrank_pos (show 0 < finrank E L by omega)
  by_contra! hne
  let f : Fin 4 → L := ![k,k*a,k*b,k*a*b]
  let V := Submodule.span E (Set.range f)
  have hv (i : Fin 4) : f i ∈ V := Submodule.subset_span ⟨_,rfl⟩
  have le : V ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · simpa [f] using h 0 0 (by decide) (by decide)
    · simpa [f] using h 1 0 (by decide) (by decide)
    · simpa [f] using h 0 1 (by decide) (by decide)
    · simpa [f] using h 1 1 (by decide) (by decide)
  have stab : (∀ u ∈ V, a*u ∈ V) ∧ (∀ u ∈ V, b*u ∈ V) := by
    rcases le.eq_or_lt with he|hl
    · constructor
      · intro u hu
        rw [he]
        apply stable_span _ hu
        intro i
        fin_cases i
        · convert h 1 0 (by decide) (by decide) using 1; simp [f,mul_comm]
        · convert h 2 0 (by decide) (by decide) using 1; simp [f]; ring
        · convert h 1 1 (by decide) (by decide) using 1; simp [f]; ring
        · convert h 2 1 (by decide) (by decide) using 1; simp [f]; ring
      · intro u hu
        rw [he]
        apply stable_span _ hu
        intro i
        fin_cases i
        · convert h 0 1 (by decide) (by decide) using 1; simp [f,mul_comm]
        · convert h 1 1 (by decide) (by decide) using 1; simp [f]; ring
        · convert h 0 2 (by decide) (by decide) using 1; simp [f]; ring
        · convert h 1 2 (by decide) (by decide) using 1; simp [f]; ring
    · have h2 : finrank E V ≤ 2 := by
        have := Submodule.finrank_lt_finrank_of_lt hl
        omega
      constructor
      · intro u hu
        rw [← pair_span hne.2 hk (hv 2) (hv 0) h2] at hu
        apply stable_span _ hu
        intro i
        fin_cases i
        · convert hv 3 using 1; simp [f]; ring
        · convert hv 1 using 1; simp [f,mul_comm]
      · intro u hu
        rw [← pair_span hne.1 hk (hv 1) (hv 0) h2] at hu
        apply stable_span _ hu
        intro i
        fin_cases i
        · convert hv 3 using 1; simp [f]; ring
        · convert hv 2 using 1; simp [f,mul_comm]
  have full : V = ⊤ := by
    apply top_unique
    intro v _
    simpa [hk] using stable_all ht stab.1 stab.2 (v/k) k (hv 0)
  have hl := Submodule.finrank_mono le
  rw [full, finrank_top] at hl
  omega
end
end Paper60.X0Aut.Grid96
