import SFTrace25
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # SFTrace25Field · the orbit contribution as the field trace from `Q(χ)` to `Q` (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Manuscript `main.tex` at `fd7834f`,
l. 516–517: "These traces lie in $\Q(\chi)$ and need not be the same for all the characters of an
orbit (for $N=25$, $\ell=2$ and $\chi$ of order $5$ they are $(3\pm\sqrt 5)/2$), so each orbit
contributes the trace from $\Q(\chi)$ to $\Q$ of these numbers."

* `Qchi χ = IntermediateField.adjoin ℚ (range χ)` (`Q(χ)`), and `Qchi_eq : Q(χ) = ℚ⟮χ(2)⟯`.
* `trace_adjoin`: for a primitive fifth root `z ∈ ℂ`, `Tr_{ℚ(z)/ℚ}(2 + z² + z³) = 6`, by
  `Algebra.trace_eq_sum_embeddings` and Mathlib's bijection between the embeddings
  `ℚ(z) → ℂ` and the primitive fifth roots (`IsPrimitiveRoot.embeddingsEquivPrimitiveRoots`).
* **Endpoint** `trace_example_25_fieldTrace`: for every `χ` mod `25` of order 5,
  `Tr_{Q(χ)/Q}(tr(⟨2⟩⁻¹T₂² | S₂(25, χ))) = 6`; this equals the sum over the four characters of
  order 5 (`trace_example_25_orbit`).
-/

set_option autoImplicit false

namespace Paper60.SFTrace25

open Complex Polynomial IntermediateField
open Paper60.OpusBases.T1R3

noncomputable section

/-- `Q(χ)`: the field generated over `ℚ` by the values of `χ`. -/
abbrev Qchi (χ : DirichletCharacter ℂ 25) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range χ)

/-- `Q(χ) = ℚ(χ(2))`. -/
theorem Qchi_eq (χ : DirichletCharacter ℂ 25) : Qchi χ = ℚ⟮χ 2⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    by_cases ha : a.val % 5 = 0
    · have hnu : ¬ IsUnit a := by
        rintro ⟨u, rfl⟩
        exact units_25' u ha
      rw [MulChar.map_nonunit χ hnu]
      exact zero_mem _
    · rw [chi_apply_unit χ a ha]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) _
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin ℚ _ ⟨2, rfl⟩

/-- The primitive fifth roots of unity in `ℂ` are `ζ₅^{e5 k}`. -/
theorem primitiveRoots_five : primitiveRoots 5 ℂ = roots5 := by
  ext y
  rw [mem_primitiveRoots (by norm_num), roots5, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hy
    obtain ⟨i, hi, rfl⟩ := ζ5_prim.eq_pow_of_pow_eq_one hy.pow_eq_one
    interval_cases i
    · exact absurd (pow_zero ζ5) (hy.ne_one (by norm_num))
    · exact ⟨3, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ζ5_prim.pow_of_coprime _ (by fin_cases k <;> decide)

theorem sum_roots5 : ∑ y ∈ roots5, (2 + y ^ 2 + y ^ 3) = 6 := by
  rw [roots5, Finset.sum_image fun _ _ _ _ h ↦ ζ5_pow_e5_inj h]
  exact sum_tk

/-- **`Tr_{ℚ(z)/ℚ}(2 + z² + z³) = 6`** for a primitive fifth root of unity `z ∈ ℂ`. -/
theorem trace_adjoin (z : ℂ) (hz : IsPrimitiveRoot z 5) (x : ℚ⟮z⟯)
    (hx : (x : ℂ) = 2 + z ^ 2 + z ^ 3) : Algebra.trace ℚ ℚ⟮z⟯ x = 6 := by
  have : NeZero (5 : ℕ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {5} ℚ ℚ⟮z⟯ := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : FiniteDimensional ℚ ℚ⟮z⟯ := IsCyclotomicExtension.finiteDimensional {5} ℚ _
  have hgen : IsPrimitiveRoot (AdjoinSimple.gen ℚ z) 5 :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hz
  have hirr : Irreducible (cyclotomic 5 ℚ) := cyclotomic.irreducible_rat (by norm_num)
  have hxg : x = 2 + AdjoinSimple.gen ℚ z ^ 2 + AdjoinSimple.gen ℚ z ^ 3 := by
    apply Subtype.ext
    rw [hx]
    simp only [IntermediateField.coe_add, IntermediateField.coe_pow, AdjoinSimple.coe_gen]
    rfl
  apply (algebraMap ℚ ℂ).injective
  rw [trace_eq_sum_embeddings ℂ, map_ofNat]
  calc ∑ σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ, σ x
      = ∑ σ : ℚ⟮z⟯ →ₐ[ℚ] ℂ, (fun y : ℂ ↦ 2 + y ^ 2 + y ^ 3) (σ (AdjoinSimple.gen ℚ z)) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [hxg]
        simp only [map_add, map_pow, map_ofNat]
    _ = ∑ y : primitiveRoots 5 ℂ, (fun y : ℂ ↦ 2 + y ^ 2 + y ^ 3) y :=
        Fintype.sum_equiv (hgen.embeddingsEquivPrimitiveRoots ℂ hirr) _
          (fun y : primitiveRoots 5 ℂ ↦ (fun y : ℂ ↦ 2 + y ^ 2 + y ^ 3) y)
          fun σ ↦ by rw [hgen.embeddingsEquivPrimitiveRoots_apply_coe]
    _ = ∑ y ∈ primitiveRoots 5 ℂ, (2 + y ^ 2 + y ^ 3) := by
        convert Finset.sum_coe_sort (primitiveRoots 5 ℂ) (fun y : ℂ ↦ 2 + y ^ 2 + y ^ 3)
    _ = 6 := by rw [primitiveRoots_five]; exact sum_roots5

theorem trace_of_eq (K : IntermediateField ℚ ℂ) (z : ℂ) (hK : K = ℚ⟮z⟯)
    (hz : IsPrimitiveRoot z 5) (x : K) (hx : (x : ℂ) = 2 + z ^ 2 + z ^ 3) :
    Algebra.trace ℚ K x = 6 := by
  subst hK
  exact trace_adjoin z hz x hx

/-- **main.tex l. 517 (fd7834f), "so each orbit contributes the trace from $\Q(\chi)$ to $\Q$ of
these numbers"**: for every Dirichlet character `χ` modulo `25` of order 5, the trace from
`Q(χ)` to `ℚ` of `tr(⟨2⟩⁻¹T₂² | S₂(25, χ)) ∈ Q(χ)` is `6`, the sum of the traces over the four
characters of order 5 (`trace_example_25_orbit`). -/
theorem trace_example_25_fieldTrace (χ : DirichletCharacter ℂ 25) (hχ : orderOf χ = 5) :
    Algebra.trace ℚ (Qchi χ)
      ⟨traceChi 25 2 Nat.prime_two cop χ, (trace_example_25 χ hχ).2.2.2.1⟩ = 6 := by
  obtain ⟨k, hk⟩ := exists_k χ hχ
  have hz : IsPrimitiveRoot (χ 2) 5 := by
    rw [hk]
    exact ζ5_prim.pow_of_coprime _ (by fin_cases k <;> decide)
  exact trace_of_eq (Qchi χ) (χ 2) (Qchi_eq χ) hz _ (trace_eq χ hχ)

end

end Paper60.SFTrace25

#print axioms Paper60.SFTrace25.Qchi_eq
#print axioms Paper60.SFTrace25.trace_adjoin
#print axioms Paper60.SFTrace25.trace_example_25_fieldTrace
