import Paper60.CMScanTargets

/-! # Primitive: reduced forms of fundamental discriminant are primitive

If `-D` is a fundamental discriminant, every form of discriminant `-D` is primitive. Indeed,
writing `f = g • f₀` with `g` the content and `f₀` primitive, `-D = g² · disc f₀` and
`disc f₀ = b₀² - 4 a₀ c₀ ≡ 0, 1 (mod 4)`. Mathlib's `IsFundamentalDiscr.eq_one_of_eq_sq_mul`
(proved prime by prime, with `p = 2` handled by the residue clause of the definition) forces
`g = 1`. Hence the filter defining `primitiveReducedForms D` is trivial. -/

namespace Paper60.CMScanWork.Primitive

open TauCeti Paper60.CMScanSpec

/-- The discriminant of an integral binary quadratic form is `0` or `1` modulo `4`. -/
theorem discrim_emod_four (f : BinaryQuadraticForm ℤ) :
    f.discrim % 4 = 0 ∨ f.discrim % 4 = 1 := by
  rw [BinaryQuadraticForm.discrim_def]
  simp only [discrim]
  have h : f.b ^ 2 - 4 * f.a * f.c = f.b ^ 2 + 4 * (-(f.a * f.c)) := by ring
  rw [h, Int.add_mul_emod_self_left, Int.sq_emod_four]
  rcases Int.even_or_odd f.b with hb | hb
  · left; simp [Int.even_iff.mp hb]
  · right; simp [Int.odd_iff.mp hb]

/-- **Content is trivial at a fundamental discriminant.** If `p` is a prime dividing the content
of a form of fundamental discriminant `Δ`, then `p² · e = Δ` with `e ≡ 0, 1 (mod 4)`, which
contradicts fundamentality; hence the form is primitive. -/
theorem isPrimitive_of_isFundamentalDiscr {f : BinaryQuadraticForm ℤ}
    (hf : Int.IsFundamentalDiscr f.discrim) : f.IsPrimitive := by
  rw [BinaryQuadraticForm.isPrimitive_iff]
  exact hf.eq_one_of_eq_sq_mul (BinaryQuadraticForm.discrim_eq_content_sq_mul f)
    (discrim_emod_four _)

/-- A prime dividing the content of a form gives a square factor `p²` of its discriminant
with cofactor `≡ 0, 1 (mod 4)`. -/
theorem prime_sq_dvd_discrim_of_dvd_content {f : BinaryQuadraticForm ℤ} {p : ℕ}
    (hp : p ∣ f.content) : ∃ e : ℤ, f.discrim = (p : ℤ) ^ 2 * e ∧ (e % 4 = 0 ∨ e % 4 = 1) := by
  obtain ⟨k, hk⟩ := hp
  refine ⟨(k : ℤ) ^ 2 * f.primPart.discrim, ?_, ?_⟩
  · rw [BinaryQuadraticForm.discrim_eq_content_sq_mul, hk]; push_cast; ring
  · rw [Int.mul_emod, Int.sq_emod_four]
    rcases discrim_emod_four f.primPart with h | h <;> rw [h] <;>
      rcases Int.emod_two_eq_zero_or_one (k : ℤ) with hk2 | hk2 <;> simp [hk2]

theorem result : Goal.Primitive := by
  intro D hD
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hD.ne_zero (by simp)
  ext f
  rw [mem_primitiveReducedForms hD0, mem_reducedForms hD0]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, isPrimitive_of_isFundamentalDiscr (h1 ▸ hD)⟩

end Paper60.CMScanWork.Primitive
