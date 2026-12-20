import Mathlib

/-! # The three quadratic square classes in a biquadratic extension -/

namespace Paper60.OpusBases.X69.Biquadratic
open scoped IntermediateField
noncomputable section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private theorem determined {x y : L} (htop : F⟮x⟯ ⊔ F⟮y⟯ = ⊤)
    {s u : L ≃ₐ[F] L} (hx : s x = u x) (hy : s y = u y) : s = u := by
  let E : IntermediateField F L :=
    (AlgHom.equalizer (s : L →ₐ[F] L) (u : L →ₐ[F] L)).toIntermediateField fun t ht => by
      simp only [AlgHom.mem_equalizer, map_inv₀] at ht ⊢
      rw [ht]
  have h : ⊤ ≤ E := by
    rw [← htop]
    exact sup_le (IntermediateField.adjoin_simple_le_iff.mpr hx)
      (IntermediateField.adjoin_simple_le_iff.mpr hy)
  exact AlgEquiv.ext fun t => show t ∈ E from h (by trivial)

private theorem signs {x : L} (h : x^2 ∈ Set.range (algebraMap F L)) (s : L ≃ₐ[F] L) :
    s x = x ∨ s x = -x := by
  obtain ⟨r, hr⟩ := h
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, ← hr, s.commutes]

/-- Every square root of an element of the base outside the base is a
rational multiple of one of the three distinguished square roots. -/
theorem square_class [IsGalois F L] [FiniteDimensional F L]
    (hd : Module.finrank F L = 4) {x y : L} (htop : F⟮x⟯ ⊔ F⟮y⟯ = ⊤)
    (hx : x^2 ∈ Set.range (algebraMap F L)) (hy : y^2 ∈ Set.range (algebraMap F L))
    {w : L} (hw : w^2 ∈ Set.range (algebraMap F L))
    (ho : w ∉ Set.range (algebraMap F L)) :
    w*x ∈ Set.range (algebraMap F L) ∨ w*y ∈ Set.range (algebraMap F L) ∨
      w*(x*y) ∈ Set.range (algebraMap F L) := by
  classical
  let := Fintype.ofFinite (L ≃ₐ[F] L)
  let f (s : L ≃ₐ[F] L) := (decide (s x = x), decide (s y = y))
  have same {z : L} (hz : z^2 ∈ Set.range (algebraMap F L)) {s u : L ≃ₐ[F] L}
      (h : decide (s z = z) = decide (u z = z)) : s z = u z := by
    have e : s z = z ↔ u z = z := by simpa using h
    by_cases h' : s z = z
    · exact h'.trans (e.mp h').symm
    · exact ((signs hz s).resolve_left h').trans
        ((signs hz u).resolve_left (mt e.mpr h')).symm
  have hb : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨fun s u eq =>
      determined htop (same hx (congrArg Prod.fst eq)) (same hy (congrArg Prod.snd eq)), ?_⟩
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd]
    decide
  obtain ⟨s,hs⟩ := hb.2 (false,true)
  obtain ⟨u,hu⟩ := hb.2 (true,false)
  have ss : s x ≠ x ∧ s y = y := by simpa [f] using hs
  have uu : u x = x ∧ u y ≠ y := by simpa [f] using hu
  have sx := (signs hx s).resolve_left ss.1
  have uy := (signs hy u).resolve_left uu.2
  have fixed (r : L) (e : s r = r) (e' : u r = r) : r ∈ Set.range (algebraMap F L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    rcases signs hx g with h|h <;> rcases signs hy g with k|k
    · have he : g = 1 := determined htop h k
      rw [he]; rfl
    · rw [determined htop (h.trans uu.1.symm) (k.trans uy.symm), e']
    · rw [determined htop (h.trans sx.symm) (k.trans ss.2.symm), e]
    · have he : g = s*u := determined htop
        (by rw [AlgEquiv.mul_apply, uu.1, sx, h])
        (by rw [AlgEquiv.mul_apply, uy, map_neg, ss.2, k])
      rw [he, AlgEquiv.mul_apply, e', e]
  rcases signs hw s with sw|sw <;> rcases signs hw u with uw|uw
  · exact (ho (fixed w sw uw)).elim
  · exact Or.inr (Or.inl (fixed _ (by rw [map_mul, sw, ss.2])
      (by rw [map_mul, uw, uy, neg_mul_neg])))
  · exact Or.inl (fixed _ (by rw [map_mul, sw, sx, neg_mul_neg]) (by rw [map_mul, uw, uu.1]))
  · exact Or.inr (Or.inr (fixed _ (by rw [map_mul, map_mul, sw, sx, ss.2, neg_mul x y, neg_mul_neg])
      (by rw [map_mul, map_mul, uw, uu.1, uy, mul_neg, neg_mul_neg])))

end
end Paper60.OpusBases.X69.Biquadratic
#print axioms Paper60.OpusBases.X69.Biquadratic.square_class
