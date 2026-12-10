import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

/-! A homogeneous form that vanishes on one evaluation image and survives on
another separates the images in high degree. Compare ranks using the projection
of the simultaneous evaluation image onto its first factor. -/

namespace Paper60.HomogeneousEvaluation

open MvPolynomial

noncomputable section

variable {K σ : Type*} [Field K] [Finite σ]
variable {E F : Type*} [Field E] [Field F] [Algebra K E] [Algebra K F]

/-- Restrict an evaluation to homogeneous polynomials of degree n. -/
def onDegree {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] A) (n : ℕ) :
    homogeneousSubmodule σ K n →ₗ[K] A :=
  φ.toLinearMap.domRestrict (homogeneousSubmodule σ K n)

/-- Dimension of the degree-n evaluation image. -/
def imageRank {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] A) (n : ℕ) : ℕ :=
  Module.finrank K (onDegree φ n).range

/-- Dimension of the image of the degree-n homogeneous space modulo the ideal. -/
def hilbertFunction (I : Ideal (MvPolynomial σ K)) (n : ℕ) : ℕ :=
  Module.finrank K ((homogeneousSubmodule σ K n).map (Ideal.Quotient.mkₐ K I).toLinearMap)

private instance finiteDegree (n : ℕ) : Module.Finite K (homogeneousSubmodule σ K n) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg σ K n)

private theorem simultaneous_upper (I : Ideal (MvPolynomial σ K))
    (φ : MvPolynomial σ K →ₐ[K] E) (ψ : MvPolynomial σ K →ₐ[K] F)
    (hφ : ∀ x ∈ I, φ x = 0) (hψ : ∀ x ∈ I, ψ x = 0) (n : ℕ) :
    Module.finrank K ((onDegree φ n).prod (onDegree ψ n)).range ≤ hilbertFunction I n := by
  let L := (Ideal.Quotient.liftₐ I φ hφ).toLinearMap.prod
    (Ideal.Quotient.liftₐ I ψ hψ).toLinearMap
  let q := onDegree (Ideal.Quotient.mkₐ K I) n
  have he : (onDegree φ n).prod (onDegree ψ n) = L.comp q := by
    ext x
    · exact (DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I φ hφ) x.val).symm
    · exact (DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I ψ hψ) x.val).symm
  rw [he, LinearMap.range_comp, ← LinearMap.range_domRestrict]
  unfold hilbertFunction
  have hf : q.range = (homogeneousSubmodule σ K n).map (Ideal.Quotient.mkₐ K I).toLinearMap :=
    LinearMap.range_domRestrict _ _
  rw [← hf]
  exact LinearMap.finrank_range_le _

/-- A separating degree-d form contributes an independent copy of the second
evaluation image in degree n to the simultaneous image in degree d+n. -/
theorem simultaneous_lower_of_separator
    (φ : MvPolynomial σ K →ₐ[K] E) (ψ : MvPolynomial σ K →ₐ[K] F)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d)
    (hφ : φ p = 0) (hψ : ψ p ≠ 0) (n : ℕ) :
    imageRank φ (d + n) + imageRank ψ n ≤
      Module.finrank K ((onDegree φ (d+n)).prod (onDegree ψ (d+n))).range := by
  let L := (onDegree φ (d+n)).prod (onDegree ψ (d+n))
  let P : L.range →ₗ[K] E := (LinearMap.fst K E F).comp L.range.subtype
  have hP : P.range = (onDegree φ (d+n)).range := by
    ext x
    constructor
    · rintro ⟨⟨_, ⟨y, rfl⟩⟩, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨L y, ⟨y, rfl⟩⟩, rfl⟩
  let B := onDegree ψ n
  have hy (x : B.range) : (0, ψ p * x.val) ∈ L.range := by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨⟨p * y.val, hp.mul y.property⟩, Prod.ext ?_ ?_⟩
    · change φ (p * y.val) = 0
      rw [map_mul, hφ, zero_mul]
    · change ψ (p * y.val) = ψ p * x.val
      rw [map_mul]
      exact congrArg (ψ p * ·) hy
  let e : B.range →ₗ[K] P.ker :=
    { toFun := fun x => ⟨⟨(0, ψ p * x.val), hy x⟩, rfl⟩
      map_add' := fun x y => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (zero_add 0).symm (mul_add _ _ _)
      map_smul' := fun c x => by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (smul_zero c).symm (mul_smul_comm _ _ _) }
  have he : Function.Injective e := by
    intro x y heq
    apply Subtype.ext
    apply mul_left_cancel₀ hψ
    exact congrArg (fun z : P.ker => z.val.val.2) heq
  have hker := LinearMap.finrank_le_finrank_of_injective he
  have hdim := P.finrank_range_add_finrank_ker
  rw [hP] at hdim
  change Module.finrank K (onDegree φ (d+n)).range + Module.finrank K B.range ≤
    Module.finrank K L.range
  omega

/-- If the sum of the two lower bounds eventually exceeds the quotient bound
for every degree shift, no homogeneous form distinguishes the two kernels.
The two domination hypotheses are ordered to match the respective separator. -/
theorem homogeneous_kernel_agree_of_growth
    (I : Ideal (MvPolynomial σ K))
    (φ : MvPolynomial σ K →ₐ[K] E) (ψ : MvPolynomial σ K →ₐ[K] F)
    (hφ : ∀ x ∈ I, φ x = 0) (hψ : ∀ x ∈ I, ψ x = 0)
    (lower₁ lower₂ upper : ℕ → ℕ)
    (hl₁ : ∀ n, lower₁ n ≤ imageRank φ n) (hl₂ : ∀ n, lower₂ n ≤ imageRank ψ n)
    (hu : ∀ n, hilbertFunction I n ≤ upper n)
    (h₁ : ∀ d, ∃ n, upper (d+n) < lower₁ (d+n) + lower₂ n)
    (h₂ : ∀ d, ∃ n, upper (d+n) < lower₂ (d+n) + lower₁ n)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    φ p = 0 ↔ ψ p = 0 := by
  constructor
  · intro h
    by_contra H
    obtain ⟨n, hn⟩ := h₁ d
    have low := simultaneous_lower_of_separator φ ψ hp h H n
    have high := (simultaneous_upper I φ ψ hφ hψ (d+n)).trans (hu (d+n))
    specialize hl₁ (d+n)
    specialize hl₂ n
    omega
  · intro h
    by_contra H
    obtain ⟨n, hn⟩ := h₂ d
    have low := simultaneous_lower_of_separator ψ φ hp h H n
    have high := (simultaneous_upper I ψ φ hψ hφ (d+n)).trans (hu (d+n))
    specialize hl₂ (d+n)
    specialize hl₁ n
    omega

/-- With quotient bound 16(n+1), two evaluations whose images grow as 9n
up to a bounded error have identical homogeneous vanishing relations. -/
theorem homogeneous_kernel_agree_of_nine_growth
    (I : Ideal (MvPolynomial σ K))
    (φ : MvPolynomial σ K →ₐ[K] E) (ψ : MvPolynomial σ K →ₐ[K] F)
    (hφ : ∀ x ∈ I, φ x = 0) (hψ : ∀ x ∈ I, ψ x = 0)
    (c₁ c₂ : ℕ)
    (hl₁ : ∀ n, 9 * n ≤ imageRank φ n + c₁) (hl₂ : ∀ n, 9 * n ≤ imageRank ψ n + c₂)
    (hu : ∀ n, hilbertFunction I n ≤ 16 * (n + 1))
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    φ p = 0 ↔ ψ p = 0 := by
  apply homogeneous_kernel_agree_of_growth I φ ψ hφ hψ
    (fun n => 9*n-c₁) (fun n => 9*n-c₂) (fun n => 16*(n+1)) _ _ hu _ _ hp
  · intro n
    specialize hl₁ n
    omega
  · intro n
    specialize hl₂ n
    omega
  · intro d
    refine ⟨7*d+c₁+c₂+17, ?_⟩
    omega
  · intro d
    refine ⟨7*d+c₁+c₂+17, ?_⟩
    omega

/-- A family with linearly independent evaluations gives a lower bound for
the dimension of the homogeneous evaluation image. -/
theorem card_le_imageRank_of_linearIndependent {ι : Type*} [Fintype ι]
    (φ : MvPolynomial σ K →ₐ[K] E) (n : ℕ) (p : ι → MvPolynomial σ K)
    (hp : ∀ i, (p i).IsHomogeneous n) (hi : LinearIndependent K (φ ∘ p)) :
    Fintype.card ι ≤ imageRank φ n := by
  let L := onDegree φ n
  let v (i : ι) : L.range := ⟨φ (p i), ⟨⟨p i, hp i⟩, rfl⟩⟩
  have hv : LinearIndependent K v := hi.of_comp L.range.subtype
  exact hv.fintype_card_le_finrank

omit [Finite σ] in
/-- A degree-preserving substitution surjective in each homogeneous degree
leaves all evaluation ranks unchanged. -/
theorem imageRank_comp_of_degree_surj
    (φ : MvPolynomial σ K →ₐ[K] E) (S : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hs : ∀ n p, p.IsHomogeneous n → (S p).IsHomogeneous n)
    (ht : ∀ n p, p.IsHomogeneous n → ∃ q, q.IsHomogeneous n ∧ S q = p)
    (n : ℕ) : imageRank (φ.comp S) n = imageRank φ n := by
  have h : (onDegree (φ.comp S) n).range = (onDegree φ n).range := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨⟨S p.val, hs n p.val p.property⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨q, hq, he⟩ := ht n p.val p.property
      exact ⟨⟨q, hq⟩, by change φ (S q) = φ p.val; rw [he]⟩
  rw [imageRank, imageRank, h]

/-- A graded substitution preserving the ideal and surjective in each degree
preserves the vanishing of every homogeneous relation of an evaluation whose
ranks have the required lower bound. -/
theorem homogeneous_kernel_comp_of_degree_surj
    (I : Ideal (MvPolynomial σ K)) (φ : MvPolynomial σ K →ₐ[K] E)
    (S : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hφ : ∀ x ∈ I, φ x = 0)
    (hI : ∀ x ∈ I, S x ∈ I)
    (hs : ∀ n p, p.IsHomogeneous n → (S p).IsHomogeneous n)
    (ht : ∀ n p, p.IsHomogeneous n → ∃ q, q.IsHomogeneous n ∧ S q = p)
    (c : ℕ) (hl : ∀ n, 9 * n ≤ imageRank φ n + c)
    (hu : ∀ n, hilbertFunction I n ≤ 16 * (n + 1))
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    φ (S p) = 0 ↔ φ p = 0 := by
  have hψ : ∀ x ∈ I, (φ.comp S) x = 0 := fun x hx => hφ _ (hI x hx)
  have he : ∀ n, 9 * n ≤ imageRank (φ.comp S) n + c := by
    intro n
    rw [imageRank_comp_of_degree_surj φ S hs ht n]
    exact hl n
  exact (homogeneous_kernel_agree_of_nine_growth I φ (φ.comp S) hφ hψ c c hl he hu hp).symm

/-- In particular, a graded algebra automorphism preserving the ideal preserves
all homogeneous evaluation relations. -/
theorem homogeneous_kernel_comp_of_graded_equiv
    (I : Ideal (MvPolynomial σ K)) (φ : MvPolynomial σ K →ₐ[K] E)
    (S : MvPolynomial σ K ≃ₐ[K] MvPolynomial σ K)
    (hφ : ∀ x ∈ I, φ x = 0)
    (hI : ∀ x ∈ I, S x ∈ I)
    (hs : ∀ n p, p.IsHomogeneous n → (S p).IsHomogeneous n)
    (hi : ∀ n p, p.IsHomogeneous n → (S.symm p).IsHomogeneous n)
    (c : ℕ) (hl : ∀ n, 9 * n ≤ imageRank φ n + c)
    (hu : ∀ n, hilbertFunction I n ≤ 16 * (n + 1))
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    φ (S p) = 0 ↔ φ p = 0 :=
  homogeneous_kernel_comp_of_degree_surj I φ S.toAlgHom hφ hI hs
    (fun n p hp => ⟨S.symm p, hi n p hp, S.apply_symm_apply p⟩) c hl hu hp

end
end Paper60.HomogeneousEvaluation
