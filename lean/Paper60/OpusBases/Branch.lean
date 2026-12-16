import Paper60.IndependentWork.QuadraticMobius
import Paper60.OpusFour.MobiusCount

/-! # Branch points of an even-degree hyperelliptic model

Let `F` be a field over an algebraically closed field `K` of characteristic zero, with a model
`y² = p(x)` (`QuadraticMobius.Model`) where `p` is squarefree of even degree at least six.
Every `K`-automorphism `σ` acts on `x` by a Möbius map `m` (`Model.exists_mobius`) and sends `y`
to `v(x)·y` (`Model.exists_apply_y`). Then `v² p = p ∘ m` in `K(X)`. Clearing denominators,
the root multiplicity at a root `r` of `p` is odd on one side, so the homogenized polynomial of
`p ∘ m` vanishes at `r`. Since the degree is even, this excludes `m(r) = ∞`, and `m(r)` is a
root of `p` (`mobOn_of_model`). This is the branch preservation used in the counting below.

`card_algEquiv_le`: if `R` lists the roots of `p` without repetition, the number of
`K`-automorphisms of `F` is at most twice the number of Möbius permutations of `R`
(`OpusFour.Mobius.images R`). Two automorphisms with the same permutation of `R` agree on `x`,
and the subgroup fixing `K(x)` has order two (`Model.card_fixing`). -/

namespace Paper60.OpusBases.Branch

open Polynomial
open Paper60.IndependentWork.QuadraticMobius
open X13ModelWork.SexticExtension (ratFuncEmb ratFuncEmb_algebraMap ratFuncEmb_injective)
open Paper60.OpusFour.Mobius
open scoped IntermediateField

noncomputable section

variable {K : Type*} [Field K]

/-- The homogenization `∑ pᵢ Aⁱ B^{n-i}` of `p` of degree `n`. -/
def homog (p A B : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * A ^ i * B ^ (p.natDegree - i)

theorem aeval_div_mul_pow (p A B : K[X]) (hB : B ≠ 0) :
    aeval (algebraMap K[X] (RatFunc K) A / algebraMap K[X] (RatFunc K) B) p *
      algebraMap K[X] (RatFunc K) B ^ p.natDegree =
        algebraMap K[X] (RatFunc K) (homog p A B) := by
  have hB' : algebraMap K[X] (RatFunc K) B ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hB
  rw [aeval_eq_sum_range, Finset.sum_mul, homog, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, div_pow,
    show algebraMap K (RatFunc K) (p.coeff i) = algebraMap K[X] (RatFunc K) (C (p.coeff i)) from
      (RatFunc.algebraMap_C _).symm]
  conv_lhs => rw [← Nat.sub_add_cancel hi', pow_add]
  field_simp

theorem eval_homog (p : K[X]) (a b c d r : K) :
    (homog p (C a * X + C b) (C c * X + C d)).eval r =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        p.coeff i * (a * r + b) ^ i * (c * r + d) ^ (p.natDegree - i) := by
  simp [homog, eval_finsetSum]

theorem eval_homog_of_ne (p : K[X]) (a b c d r : K) (h : c * r + d ≠ 0) :
    (homog p (C a * X + C b) (C c * X + C d)).eval r =
      (c * r + d) ^ p.natDegree * p.eval ((a * r + b) / (c * r + d)) := by
  rw [eval_homog, eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hs : (c * r + d) ^ p.natDegree = (c * r + d) ^ (p.natDegree - i) * (c * r + d) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  have hi0 : (c * r + d) ^ i ≠ 0 := pow_ne_zero _ h
  have e : (c * r + d) ^ (p.natDegree - i) * (c * r + d) ^ i *
      (p.coeff i * ((a * r + b) ^ i / (c * r + d) ^ i)) =
      p.coeff i * (a * r + b) ^ i * (c * r + d) ^ (p.natDegree - i) *
        ((c * r + d) ^ i / (c * r + d) ^ i) := by ring
  rw [hs, div_pow, e, div_self hi0, mul_one]

theorem eval_homog_of_eq (p : K[X]) (a b c d r : K) (h : c * r + d = 0) :
    (homog p (C a * X + C b) (C c * X + C d)).eval r =
      p.leadingCoeff * (a * r + b) ^ p.natDegree := by
  rw [eval_homog, Finset.sum_eq_single p.natDegree]
  · rw [Nat.sub_self, pow_zero, mul_one]
    rfl
  · intro i hi hne
    have hlt : i < p.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    rw [h, zero_pow (by omega), mul_zero]
  · intro h'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h'

theorem mobiusOf_eq_div (a b c d : K) :
    RatFunc.mobiusOf a b c d =
      algebraMap K[X] (RatFunc K) (C a * X + C b) / algebraMap K[X] (RatFunc K) (C c * X + C d) := by
  rw [RatFunc.mobiusOf_def]
  simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]

theorem den_ne_zero {a b c d : K} (hdet : a * d - b * c ≠ 0) : (C c * X + C d : K[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun q : K[X] ↦ q.coeff 1) h
  have h0 := congrArg (fun q : K[X] ↦ q.coeff 0) h
  simp at h1 h0
  apply hdet
  rw [h1, h0]
  ring

/-- Root multiplicity of a power. -/
theorem rootMultiplicity_pow' {q : K[X]} (hq : q ≠ 0) (r : K) (n : ℕ) :
    rootMultiplicity r (q ^ n) = n * rootMultiplicity r q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih]
    ring

variable [CharZero K] [IsAlgClosed K] {F : Type*} [Field F] [Algebra K F]
variable {p : K[X]} {x y : F} (m : Model p x y)

omit [CharZero K] [IsAlgClosed K] in
include m in
theorem y_ne_zero (hp : p ≠ 0) : y ≠ 0 := by
  intro hy
  have h := m.square
  rw [hy, zero_pow two_ne_zero] at h
  exact m.transcendental ⟨p, hp, h.symm⟩

include m in
/-- **Branch preservation.** For a squarefree model of even degree at least six, the Möbius map
of an automorphism is finite at the roots of `p` and maps them to roots of `p`. -/
theorem mobOn_of_model (hp : Squarefree p) (hdeg : 5 ≤ p.natDegree) (heven : Even p.natDegree)
    (σ : F ≃ₐ[K] F) (a b c d : K) (hdet : a * d - b * c ≠ 0)
    (hσ : σ x = ratFuncEmb x m.transcendental (RatFunc.mobiusOf a b c d)) (r : K)
    (hr : p.IsRoot r) : c * r + d ≠ 0 ∧ p.IsRoot ((a * r + b) / (c * r + d)) := by
  obtain ⟨v, hv⟩ := m.exists_apply_y hp hdeg σ
  set e := ratFuncEmb x m.transcendental
  have hp0 : p ≠ 0 := hp.ne_zero
  -- `p ∘ m = v² p` in `K(X)`
  have key : aeval (RatFunc.mobiusOf a b c d) p = v ^ 2 * algebraMap K[X] (RatFunc K) p := by
    apply ratFuncEmb_injective m.transcendental
    have hs : aeval (σ x) p = σ (aeval x p) := Polynomial.aeval_algHom_apply σ.toAlgHom x p
    rw [← Polynomial.aeval_algHom_apply, ← hσ, hs, ← m.square, map_pow, hv, map_mul, map_pow,
      ratFuncEmb_algebraMap, ← m.square]
    ring
  set A : K[X] := C a * X + C b
  set B : K[X] := C c * X + C d
  have hB : B ≠ 0 := den_ne_zero hdet
  have hH := aeval_div_mul_pow p A B hB
  rw [← mobiusOf_eq_div, key] at hH
  -- clear the denominator of `v`
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hv
    exact y_ne_zero m hp0 ((map_eq_zero_iff σ σ.injective).mp hv)
  have hnum : v.num ≠ 0 := RatFunc.num_ne_zero hv0
  have hden : v.denom ≠ 0 := RatFunc.denom_ne_zero v
  have hpoly : v.num ^ 2 * p * B ^ p.natDegree = homog p A B * v.denom ^ 2 := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    have hd : algebraMap K[X] (RatFunc K) v.denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr hden
    have e1 : v * algebraMap K[X] (RatFunc K) v.denom = algebraMap K[X] (RatFunc K) v.num :=
      (eq_div_iff hd).mp (RatFunc.num_div_denom v).symm
    rw [map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, ← hH, ← e1]
    ring
  -- the homogenized polynomial vanishes at `r`
  have hroot : (homog p A B).IsRoot r := by
    by_contra hne
    have hl : v.num ^ 2 * p * B ^ p.natDegree ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hnum) hp0) (pow_ne_zero _ hB)
    have hm := congrArg (rootMultiplicity r) hpoly
    have hrhs : homog p A B * v.denom ^ 2 ≠ 0 := hpoly ▸ hl
    rw [rootMultiplicity_mul hl, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hnum) hp0),
      rootMultiplicity_mul hrhs, rootMultiplicity_eq_zero hne, rootMultiplicity_pow' hnum,
      rootMultiplicity_pow' hB, rootMultiplicity_pow' hden] at hm
    have h1 : rootMultiplicity r p = 1 := by
      have hle := rootMultiplicity_le_one_of_separable
        ((PerfectField.separable_iff_squarefree).mpr hp) r
      have hpos := (rootMultiplicity_pos hp0).mpr hr
      omega
    obtain ⟨k, hk⟩ := heven
    rw [h1, hk] at hm
    have hkk : (k + k) * rootMultiplicity r B = 2 * (k * rootMultiplicity r B) := by ring
    omega
  have hev : (homog p A B).eval r = 0 := hroot
  have hcr : c * r + d ≠ 0 := by
    intro hz
    rw [eval_homog_of_eq p a b c d r hz] at hev
    have har : a * r + b ≠ 0 := by
      intro ha
      apply hdet
      have hrz : (a * d - b * c) * r = 0 := by linear_combination d * ha - b * hz
      rcases mul_eq_zero.mp hrz with h | h
      · exact h
      · subst h
        simp only [mul_zero, zero_add] at ha hz
        rw [ha, hz]
        ring
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp0) (pow_ne_zero _ har) hev
  refine ⟨hcr, ?_⟩
  rw [eval_homog_of_ne p a b c d r hcr] at hev
  exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hcr)

/-! ### Counting -/

omit [CharZero K] [IsAlgClosed K] in
theorem images_finite (R : List K) (hR : R.Nodup) : (images R).Finite := by
  classical
  apply (R.permutations.toFinset.finite_toSet).subset
  rintro L ⟨mm, rfl⟩
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
  have hnd : (R.map (mob mm.a mm.b mm.c mm.d)).Nodup :=
    List.Nodup.map_on (fun z hz w hw e ↦ mob_inj mm.det (mm.fin z hz) (mm.fin w hw) e) hR
  have hsub : R.map (mob mm.a mm.b mm.c mm.d) ⊆ R := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    exact mm.maps z hz
  exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)

omit [CharZero K] [IsAlgClosed K] in
/-- Two Möbius transformations agreeing at three distinct points are equal in `K(X)`. -/
theorem mobiusOf_eq_of_three {a b c d a' b' c' d' : K} (hdet : a * d - b * c ≠ 0)
    (hdet' : a' * d' - b' * c' ≠ 0) (z : Fin 3 → K) (hz : Function.Injective z)
    (hf : ∀ i, c * z i + d ≠ 0) (hf' : ∀ i, c' * z i + d' ≠ 0)
    (he : ∀ i, mob a b c d (z i) = mob a' b' c' d' (z i)) :
    RatFunc.mobiusOf a b c d = RatFunc.mobiusOf a' b' c' d' := by
  set Q : K[X] := C (a * c' - a' * c) * X ^ 2 + C (a * d' + b * c' - a' * d - b' * c) * X +
    C (b * d' - b' * d)
  have hQ : Q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hz
    · intro i
      have h := he i
      unfold mob at h
      rw [div_eq_div_iff (hf i) (hf' i)] at h
      simp only [Q, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      linear_combination h
    · simp only [Fintype.card_fin]
      exact lt_of_le_of_lt natDegree_quadratic_le (by norm_num)
  have hB := den_ne_zero hdet
  have hB' := den_ne_zero hdet'
  have inj := IsFractionRing.injective K[X] (RatFunc K)
  rw [mobiusOf_eq_div, mobiusOf_eq_div, div_eq_div_iff ((map_ne_zero_iff _ inj).mpr hB)
    ((map_ne_zero_iff _ inj).mpr hB'), ← map_mul, ← map_mul]
  congr 1
  have e : (C a * X + C b) * (C c' * X + C d') - (C a' * X + C b') * (C c * X + C d) = Q := by
    simp only [Q, map_sub, map_add, map_mul]
    ring
  exact sub_eq_zero.mp (e.trans hQ)

variable {p : K[X]} {x y : F}

/-- **The automorphism bound.** If `R` lists the roots of the squarefree even-degree `p` without
repetition, then `F` has at most `2 · #(Möbius permutations of R)` automorphisms over `K`. -/
theorem card_algEquiv_le (m : Model p x y) (hp : Squarefree p) (hdeg : 5 ≤ p.natDegree)
    (heven : Even p.natDegree) (R : List K) (hR : R.Nodup) (hroots : ∀ z, p.IsRoot z ↔ z ∈ R)
    (h3 : 3 ≤ R.length) : Nat.card (F ≃ₐ[K] F) ≤ 2 * (images R).ncard := by
  classical
  choose a b c d hdet hσ using fun σ : F ≃ₐ[K] F ↦ m.exists_mobius hp hdeg σ
  have hmo := fun σ z hz ↦
    mobOn_of_model m hp hdeg heven σ (a σ) (b σ) (c σ) (d σ) (hdet σ) (hσ σ) z ((hroots z).mpr hz)
  let mo : (F ≃ₐ[K] F) → MobOn R := fun σ ↦
    ⟨a σ, b σ, c σ, d σ, hdet σ, fun z hz ↦ (hmo σ z hz).1, fun z hz ↦ (hroots _).mp (hmo σ z hz).2⟩
  let Φ : (F ≃ₐ[K] F) → images R := fun σ ↦
    ⟨R.map (mob (a σ) (b σ) (c σ) (d σ)), mo σ, rfl⟩
  obtain ⟨z₁, z₂, z₃, rest, rfl⟩ : ∃ z₁ z₂ z₃ rest, R = z₁ :: z₂ :: z₃ :: rest := by
    rcases R with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, rest⟩⟩⟩ <;> simp at h3 ⊢
  have hzR : ∀ i : Fin 3, ![z₁, z₂, z₃] i ∈ z₁ :: z₂ :: z₃ :: rest := by
    intro i; fin_cases i <;> simp
  have hzi : Function.Injective ![z₁, z₂, z₃] := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hR
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hfib : ∀ σ τ, Φ σ = Φ τ → σ x = τ x := by
    intro σ τ h
    have hl := congrArg Subtype.val h
    simp only [Φ, List.map_inj_left] at hl
    rw [hσ σ, hσ τ, mobiusOf_eq_of_three (hdet σ) (hdet τ) _ hzi
      (fun i ↦ (mo σ).fin _ (hzR i)) (fun i ↦ (mo τ).fin _ (hzR i)) (fun i ↦ hl _ (hzR i))]
  have hfix : ∀ σ τ : F ≃ₐ[K] F, σ x = τ x → τ⁻¹ * σ ∈ K⟮x⟯.fixingSubgroup := by
    intro σ τ h
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have hext : ((τ⁻¹ * σ : F ≃ₐ[K] F) : F →ₐ[K] F).comp K⟮x⟯.val = K⟮x⟯.val := by
      apply IntermediateField.algHom_ext_of_eq_adjoin (hS := rfl)
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      simp [AlgEquiv.mul_apply, h]
    intro z hz
    exact congrArg (fun φ : K⟮x⟯ →ₐ[K] F ↦ φ ⟨z, hz⟩) hext
  let rep : images (z₁ :: z₂ :: z₃ :: rest) → (F ≃ₐ[K] F) := Function.invFun Φ
  have hrep : ∀ σ, Φ (rep (Φ σ)) = Φ σ := fun σ ↦ Function.invFun_eq ⟨σ, rfl⟩
  let ι : (F ≃ₐ[K] F) → images (z₁ :: z₂ :: z₃ :: rest) × K⟮x⟯.fixingSubgroup := fun σ ↦
    (Φ σ, ⟨(rep (Φ σ))⁻¹ * σ, hfix σ (rep (Φ σ)) (hfib _ _ (hrep σ)).symm⟩)
  have hι : Function.Injective ι := by
    intro σ σ' h
    simp only [ι, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact mul_left_cancel h2
  have : Finite (images (z₁ :: z₂ :: z₃ :: rest)) := (images_finite _ hR).to_subtype
  have hc2 := m.card_fixing hp (by omega)
  have : Finite K⟮x⟯.fixingSubgroup := Nat.finite_of_card_ne_zero (by rw [hc2]; norm_num)
  calc Nat.card (F ≃ₐ[K] F) ≤ Nat.card (images (z₁ :: z₂ :: z₃ :: rest) × K⟮x⟯.fixingSubgroup) :=
        Nat.card_le_card_of_injective ι hι
    _ = 2 * (images (z₁ :: z₂ :: z₃ :: rest)).ncard := by
        rw [Nat.card_prod, hc2, mul_comm]
        rfl

end

end Paper60.OpusBases.Branch
