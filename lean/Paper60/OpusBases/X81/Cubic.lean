import Paper60.OpusBases.Lift
import Paper60.OpusFour.Sextics
import Paper60.X13ModelWork.SexticExtension.Result

/-! # The cyclic cubic `y³ = t⁶ + 9 t³ + 27`

Let `F` be a field over `ℂ` with `t` transcendental and `y³ = g(t)`, `g = s⁶ + 9 s³ + 27`.

* `g` is monic with integer coefficients, splits into six distinct linear factors modulo 19, and
  exactly six Möbius transformations of `𝔽₁₉` permute its roots (`sexZ_roots`, `stab`). Hence `g`
  is squarefree over `ℂ` (`squarefree`).
* No element of `ℂ(t)` has cube `g(t)` (`no_cube`), so `X³ − g(t)` is the minimal polynomial of
  `y` over `ℂ(t)` and `1, y, y²` are independent over `ℂ(t)` (`coeffs_eq_zero`).
* If `ℂ(t, y) = F`, then at most three automorphisms of `F` fix `ℂ(t)` (`card_fixing_le`). -/

namespace Paper60.OpusBases.X81

open Polynomial
open scoped IntermediateField

noncomputable section

/-- The branch sextic `s⁶ + 9 s³ + 27`. -/
def sexZ : ℤ[X] := X ^ 6 + C 9 * X ^ 3 + C 27

theorem sexZ_monic : sexZ.Monic := by
  unfold sexZ
  monicity!

theorem sexZ_natDegree : sexZ.natDegree = 6 := by
  unfold sexZ
  compute_degree!

/-- The branch sextic over `ℂ`. -/
abbrev gC : ℂ[X] := sexZ.map (Int.castRingHom ℂ)

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

theorem sexZ_roots :
    ∀ s ∈ ([5, 8, 12, 16, 17, 18] : List (ZMod 19)), (sexZ.map (Int.castRingHom (ZMod 19))).IsRoot s := by
  have h : ∀ s ∈ ([5, 8, 12, 16, 17, 18] : List (ZMod 19)), s ^ 6 + 9 * s ^ 3 + 27 = 0 := by
    decide +kernel
  intro s hs
  have := h s hs
  simp only [IsRoot, eval_map, sexZ, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_ofNat, eq_intCast, Int.cast_ofNat]
  linear_combination this

theorem roots_nodup : ([5, 8, 12, 16, 17, 18] : List (ZMod 19)).Nodup := by decide

theorem stab : OpusFour.Mobius.stabCountF ([5, 8, 12, 16, 17, 18] : List (ZMod 19)) = 6 := by
  rw [← OpusFour.Sextics.stabCount_eq_stabCountF]
  decide +kernel

/-- **`g` is squarefree over `ℂ`** (its six reductions modulo `19` are distinct). -/
theorem squarefree : Squarefree gC := by
  obtain ⟨R, -, -, hrnd, -, -⟩ := Lift.ncard_images_le_of_split sexZ 19 sexZ_monic 5 8 12
    [16, 17, 18] roots_nodup (by rw [sexZ_natDegree]; rfl) sexZ_roots
  have hne : gC ≠ 0 := (sexZ_monic.map (Int.castRingHom ℂ)).ne_zero
  exact ((nodup_roots_iff_of_splits hne (IsAlgClosed.splits _)).mp hrnd).squarefree

theorem gC_natDegree : gC.natDegree = 6 := by
  rw [sexZ_monic.natDegree_map, sexZ_natDegree]

variable {F : Type*} [Field F] [Algebra ℂ F]

/-- **No element of `ℂ(t)` has cube `g(t)`.** -/
theorem no_cube {t z : F} (ht : Transcendental ℂ t) (hz : z ∈ ℂ⟮t⟯) :
    z ^ 3 ≠ aeval t gC := by
  intro hy
  set e := RatFunc.algEquivOfTranscendental t ht
  obtain ⟨r, hr⟩ := e.surjective ⟨z, hz⟩
  have hzr : z = aeval t r.num / aeval t r.denom := by
    have := RatFunc.algEquivOfTranscendental_apply t ht r
    rw [hr] at this
    exact this
  have hD : aeval t r.denom ≠ 0 := by
    intro h0
    exact r.denom_ne_zero ((transcendental_iff.mp ht) _ h0)
  rw [hzr, div_pow, div_eq_iff (pow_ne_zero _ hD)] at hy
  have hpoly : r.num ^ 3 = r.denom ^ 3 * gC := by
    have : aeval t (r.num ^ 3 - r.denom ^ 3 * gC) = 0 := by
      simp only [map_sub, map_mul, map_pow]
      linear_combination hy
    exact sub_eq_zero.mp ((transcendental_iff.mp ht) _ this)
  have hcop := RatFunc.isCoprime_num_denom r
  have hdvd : r.denom ^ 3 ∣ r.num ^ 3 := ⟨gC, hpoly⟩
  have hDu : IsUnit (r.denom ^ 3) := (IsCoprime.pow hcop).symm.isUnit_of_dvd' dvd_rfl hdvd
  obtain ⟨d0, hd0, hDd⟩ := Polynomial.isUnit_iff.mp hDu
  have hd0' : d0 ≠ 0 := hd0.ne_zero
  have hf : gC = C d0⁻¹ * r.num ^ 3 := by
    rw [hpoly, ← hDd, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd0', C_1, one_mul]
  have hNu : IsUnit r.num := squarefree r.num ⟨C d0⁻¹ * r.num, by rw [hf]; ring⟩
  obtain ⟨n0, -, hNn⟩ := Polynomial.isUnit_iff.mp hNu
  have h6 := gC_natDegree
  rw [hf, ← hNn, ← C_pow, ← C_mul, natDegree_C] at h6
  norm_num at h6

theorem aeval_mem {t : F} (P : ℂ[X]) : aeval t P ∈ ℂ⟮t⟯ :=
  IntermediateField.algebra_adjoin_le_adjoin ℂ {t} (Polynomial.aeval_mem_adjoin_singleton ℂ t)

/-- The constant `g(t)` as an element of `ℂ(t)`. -/
private def gt {t : F} : ℂ⟮t⟯ :=
  ⟨aeval t gC, aeval_mem gC⟩

/-- The cubic `X³ − g(t)` over `ℂ(t)`. -/
private def cubicPoly (t : F) : ℂ⟮t⟯[X] := X ^ 3 - C (gt (t := t))

private theorem cubicPoly_monic (t : F) : (cubicPoly t).Monic := by
  unfold cubicPoly
  monicity!

private theorem cubicPoly_natDegree (t : F) : (cubicPoly t).natDegree = 3 := by
  unfold cubicPoly
  compute_degree!

private theorem cubicPoly_irreducible {t : F} (ht : Transcendental ℂ t) :
    Irreducible (cubicPoly t) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubicPoly_natDegree]; decide
  · intro ρ hρ
    simp only [cubicPoly, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hρ
    apply no_cube ht ρ.2
    have := congrArg (fun w : ℂ⟮t⟯ ↦ (w : F)) hρ
    simpa [gt] using this

private theorem minpoly_eq {t y : F} (ht : Transcendental ℂ t) (hy : y ^ 3 = aeval t gC) :
    minpoly ℂ⟮t⟯ y = cubicPoly t := by
  refine (minpoly.eq_of_irreducible_of_monic (cubicPoly_irreducible ht) ?_
    (cubicPoly_monic t)).symm
  simp only [cubicPoly, map_sub, map_pow, aeval_X, aeval_C]
  rw [hy]
  simp [gt]

/-- **`1, y, y²` are independent over `ℂ(t)`.** -/
theorem coeffs_eq_zero {t y : F} (ht : Transcendental ℂ t) (hy : y ^ 3 = aeval t gC)
    (P₀ P₁ P₂ : ℂ[X]) (h : aeval t P₀ + aeval t P₁ * y + aeval t P₂ * y ^ 2 = 0) :
    P₀ = 0 ∧ P₁ = 0 ∧ P₂ = 0 := by
  let p (P : ℂ[X]) : ℂ⟮t⟯ := ⟨aeval t P, aeval_mem P⟩
  let q : ℂ⟮t⟯[X] := C (p P₂) * X ^ 2 + C (p P₁) * X + C (p P₀)
  have hq : aeval y q = 0 := by
    simp only [q, map_add, map_mul, map_pow, aeval_X, aeval_C]
    change ((aeval t P₂ : F) * y ^ 2 + aeval t P₁ * y + aeval t P₀) = 0
    linear_combination h
  have hq0 : q = 0 := by
    by_contra hne
    have hdvd := minpoly.dvd ℂ⟮t⟯ y hq
    rw [minpoly_eq ht hy] at hdvd
    have hle := natDegree_le_of_dvd hdvd hne
    rw [cubicPoly_natDegree] at hle
    have : q.natDegree ≤ 2 := by
      simp only [q]
      compute_degree
    omega
  have hc (i : ℕ) := congrArg (fun r : ℂ⟮t⟯[X] ↦ r.coeff i) hq0
  have e0 := hc 0
  have e1 := hc 1
  have e2 := hc 2
  simp [q, coeff_X, coeff_X_pow, coeff_C] at e0 e1 e2
  have z (P : ℂ[X]) (hP : p P = 0) : P = 0 :=
    (transcendental_iff.mp ht) P (congrArg (fun w : ℂ⟮t⟯ ↦ (w : F)) hP)
  exact ⟨z _ e0, z _ e1, z _ e2⟩

/-- **At most three automorphisms fix `ℂ(t)`** when `F = ℂ(t, y)`. -/
theorem card_fixing_le {t y : F} (ht : Transcendental ℂ t) (hy : y ^ 3 = aeval t gC)
    (hgen : ℂ⟮t, y⟯ = ⊤) : Nat.card ℂ⟮t⟯.fixingSubgroup ≤ 3 := by
  set E := ℂ⟮t⟯
  have hint : IsIntegral E y := by
    refine ⟨cubicPoly t, cubicPoly_monic t, ?_⟩
    rw [← aeval_def]
    simp only [cubicPoly, map_sub, map_pow, aeval_X, aeval_C]
    rw [hy]
    simp [gt]
  have htop : E⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℂ
    rw [IntermediateField.restrictScalars_top, IntermediateField.adjoin_adjoin_left]
    rw [show ({t} : Set F) ∪ {y} = {t, y} by ext; simp [or_comm]]
    exact hgen
  have hfin : Module.finrank E F = 3 := by
    rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint,
      minpoly_eq ht hy, cubicPoly_natDegree]
  have : FiniteDimensional E F := Module.finite_of_finrank_eq_succ hfin
  calc Nat.card E.fixingSubgroup = Nat.card (F ≃ₐ[E] F) :=
        Nat.card_congr (IntermediateField.fixingSubgroupEquiv E).toEquiv
    _ ≤ Nat.card (F →ₐ[E] F) := by
        apply Nat.card_le_card_of_injective (fun f : F ≃ₐ[E] F ↦ (f : F →ₐ[E] F))
        intro f g h
        exact AlgEquiv.coe_toAlgHom_injective h
    _ ≤ Module.finrank E F := card_algHom_le_finrank E F F
    _ = 3 := hfin

end

end Paper60.OpusBases.X81

#print axioms Paper60.OpusBases.X81.stab
#print axioms Paper60.OpusBases.X81.no_cube
#print axioms Paper60.OpusBases.X81.coeffs_eq_zero
#print axioms Paper60.OpusBases.X81.card_fixing_le
