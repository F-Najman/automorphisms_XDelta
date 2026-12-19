import Paper60.X0Aut.Grid96.Forms
import Paper60.Level63CanonicalFieldGeneration
import Paper60.Row30.Canonical
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-! A (4,4) model on the compact curve. Section evaluation follows the
method of OpusBases.X38.Sections. -/
namespace Paper60.X0Aut.Grid96
open TauCeti TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open scoped UpperHalfPlane IntermediateField
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev K := MeromorphicFunction XX
local instance : CharZero K := Algebra.charZero_of_charZero ℂ K
local instance : CompactSpace XX :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType XX :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

def r (i : Fin 9) : K := ratio (section96 i)
theorem r_mem (i : Fin 9) : r i ∈ riemannRochSpace poles := ratio_mem _
private def pt (τ : ℍ) : XX := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 9) (τ : ℍ) :
    r i (pt τ) = ((section96 i τ / denomX τ : ℂ) : OnePoint ℂ) :=
  ratio_apply_ofQuotient _ _

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G k) (hm : LinearIndependent ℂ m)
    (x : ι → K) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
    (hx : ∀ i τ, x i (pt τ) = ((m i τ / d τ : ℂ) : OnePoint ℂ)) :
    LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff] at hm ⊢
  intro c hc
  apply hm c
  ext τ
  let ev : ModularForm G k →ₗ[ℂ] ℂ :=
    { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change ev _ = ev 0
  rw [map_sum, map_zero]
  simp only [map_smul, smul_eq_mul]
  have he (i : ι) (_ : i ∈ Finset.univ) :
      (c i • x i) (pt τ) = ((c i * (ev (m i) / d τ) : ℂ) : OnePoint ℂ) := by
    rw [Algebra.smul_def]
    exact mul_apply_of_eq_coe (congrFun (coe_algebraMap (c i)) _) (hx i τ)
  have e := sum_apply_of_eq_coe he
  rw [hc] at e
  simpa [← mul_div_assoc, ← Finset.sum_div, hd, div_eq_zero_iff] using e.symm

theorem r_independent : LinearIndependent ℂ r :=
  lift_independence _ sections_independent r (fun τ => denomX τ) denomX_ne_zero r_apply

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 24 => r (pairs a).1 * r (pairs a).2) := by
  apply lift_independence _ products_independent _ (fun τ => denomX τ ^ 2)
    (fun τ => pow_ne_zero 2 (denomX_ne_zero τ))
  intro a τ
  rw [mul_apply_of_eq_coe (r_apply (pairs a).1 τ) (r_apply (pairs a).2 τ)]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change _ = section96 (pairs a).1 τ * section96 (pairs a).2 τ / denomX τ ^ 2
  ring

private theorem ext_interior {F G : K} (he : ∀ τ : ℍ, F (pt τ) = G (pt τ)) : F = G := by
  apply MeromorphicFunction.ext
  apply congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous _)
  rintro _ ⟨p, rfl⟩
  exact Quotient.inductionOn p he

/-! ### Evaluating polynomial expressions in the `rᵢ` on the interior -/

/-- `F` takes the finite value `v τ` at the image of every `τ ∈ ℍ`. -/
private def HasVal (F : K) (v : ℍ → ℂ) : Prop := ∀ τ, F (pt τ) = ((v τ : ℂ) : OnePoint ℂ)

private theorem HasVal.add {F F' : K} {v v' : ℍ → ℂ} (h : HasVal F v) (h' : HasVal F' v') :
    HasVal (F + F') (v + v') := fun τ ↦ add_apply_of_eq_coe (h τ) (h' τ)

private theorem HasVal.sub {F F' : K} {v v' : ℍ → ℂ} (h : HasVal F v) (h' : HasVal F' v') :
    HasVal (F - F') (v - v') := fun τ ↦ sub_apply_of_eq_coe (h τ) (h' τ)

private theorem HasVal.mul {F F' : K} {v v' : ℍ → ℂ} (h : HasVal F v) (h' : HasVal F' v') :
    HasVal (F * F') (v * v') := fun τ ↦ mul_apply_of_eq_coe (h τ) (h' τ)

private theorem HasVal.pow {F : K} {v : ℍ → ℂ} (h : HasVal F v) (n : ℕ) :
    HasVal (F ^ n) (v ^ n) := fun τ ↦ pow_apply_of_eq_coe (h τ) n

private theorem HasVal.ofNat (n : ℕ) [n.AtLeastTwo] :
    HasVal (OfNat.ofNat n : K) (fun _ ↦ (OfNat.ofNat n : ℂ)) := fun τ ↦ by
  rw [show (OfNat.ofNat n : K) = algebraMap ℂ K (OfNat.ofNat n) from (map_ofNat _ n).symm]
  exact congrFun (MeromorphicFunction.coe_algebraMap (OfNat.ofNat n : ℂ)) (pt τ)

private theorem HasVal.r (i : Fin 9) : HasVal (r i) (fun τ ↦ section96 i τ / denomX τ) :=
  r_apply i

private theorem HasVal.eq_zero {F : K} {v : ℍ → ℂ} (h : HasVal F v) (hv : ∀ τ, v τ = 0) :
    F = 0 := by
  apply ext_interior
  intro τ
  rw [h τ, hv τ]
  exact (congrFun (MeromorphicFunction.coe_algebraMap (0 : ℂ)) (pt τ)).symm.trans
    (by rw [map_zero])

theorem pair_eq {i j k l : Fin 9} (h : ∀ n : Fin 65, qmul i j n - qmul k l n = 0) :
    r i * r j = r k * r l := by
  apply ext_interior
  intro τ
  rw [mul_apply_of_eq_coe (r_apply i τ) (r_apply j τ),
    mul_apply_of_eq_coe (r_apply k τ) (r_apply l τ)]
  have he : section96 i τ * section96 j τ = section96 k τ * section96 l τ :=
    DFunLike.congr_fun (quad h) τ
  rw [div_mul_div_comm, div_mul_div_comm, he]

theorem relation : r 7 * r 7 + r 1 * r 1 - 2 * (r 4 * r 4) + r 2 * r 5 +
    r 5 * r 8 - r 0 * r 3 - r 3 * r 6 = 0 := by
  apply HasVal.eq_zero
  · repeat' first | with_reducible apply HasVal.sub | with_reducible apply HasVal.add |
      with_reducible apply HasVal.mul | with_reducible apply HasVal.r |
      with_reducible apply HasVal.ofNat
  · intro τ
    have e : section96 7 τ * section96 7 τ + section96 1 τ * section96 1 τ -
        2 * (section96 4 τ * section96 4 τ) + section96 2 τ * section96 5 τ +
        section96 5 τ * section96 8 τ - section96 0 τ * section96 3 τ -
        section96 3 τ * section96 6 τ = 0 := DFunLike.congr_fun curveQuad τ
    have hd := denomX_ne_zero τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination e

theorem denom_eq : r 1 - r 7 = 4 := by
  have he : section96 1 - section96 7 = (4 : ℂ) • denomX := by
    norm_num [section96, changeGrid, denomX, Fin.sum_univ_succ]
    module
  apply ext_interior
  intro τ
  rw [sub_apply_of_eq_coe (r_apply 1 τ) (r_apply 7 τ), ← sub_div,
    show section96 1 τ - section96 7 τ = 4 * denomX τ from DFunLike.congr_fun he τ,
    mul_div_cancel_right₀ _ (denomX_ne_zero τ)]
  exact ((congrFun (MeromorphicFunction.coe_algebraMap (4 : ℂ)) (pt τ)).symm.trans
    (by rw [map_ofNat]))

def x := r 3 / r 0
def y := r 1 / r 0
theorem h0 : r 0 ≠ 0 := r_independent.ne_zero 0
theorem r1 : r 1 = r 0 * y := (mul_div_cancel₀ _ h0).symm
theorem r3 : r 3 = r 0 * x := (mul_div_cancel₀ _ h0).symm
theorem r2 : r 2 = r 0 * y^2 := by
  apply mul_left_cancel₀ h0
  rw [pair_eq quad0, r1]; ring
theorem r6 : r 6 = r 0 * x^2 := by
  apply mul_left_cancel₀ h0
  rw [pair_eq quad1, r3]; ring
theorem r4 : r 4 = r 0 * x * y := by
  apply mul_left_cancel₀ h0
  rw [pair_eq quad2, r3, r1]; ring
theorem r5 : r 5 = r 0 * x * y^2 := by
  apply mul_left_cancel₀ h0
  rw [pair_eq quad3, r3, r2]; ring
theorem r7 : r 7 = r 0 * x^2 * y := by
  apply mul_left_cancel₀ h0
  rw [pair_eq quad4, r6, r1]; ring
theorem r8 : r 8 = r 0 * x^2 * y^2 := by
  apply mul_left_cancel₀ h0
  rw [pair_eq quad5, r6, r2]; ring

theorem model : (x^2-1)^2 * y^2 + x*(x^2+1)*(y^4-1) = 0 := by
  have he := relation
  rw [r7,r1,r4,r2,r5,r8,r3,r6] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 h0)
  rw [mul_zero]
  linear_combination he

theorem grid (i : Fin 9) : r i = r 0 * x^(i.val / 3) * y^(i.val % 3) := by
  fin_cases i <;> norm_num [r1,r2,r3,r4,r5,r6,r7,r8]

theorem generated : ℂ⟮x, y⟯ = ⊤ := by
  let L := ℂ⟮x,y⟯
  have hx : x ∈ L := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hy : y ∈ L := IntermediateField.subset_adjoin ℂ _ (by simp)
  have he := denom_eq
  rw [r1, r7, mul_assoc, ← mul_sub] at he
  have hd : y - x^2*y ≠ 0 := right_ne_zero_of_mul (he ▸ (by norm_num : (4 : K) ≠ 0))
  have hz : r 0 ∈ L := by
    rw [show r 0 = 4 / (y - x^2*y) from (eq_div_iff hd).mpr he]
    exact L.div_mem (by simp) (L.sub_mem hy (L.mul_mem (pow_mem hx (2 : ℕ)) hy))
  have ht := adjoin_eq_top_of_eighteen_independent_products MeromorphicFunction.isFunctionField r
    poles_nonneg poles_degree.le r_mem (fun i => pairs (Fin.castLE (by decide) i))
    (products_r_independent.comp _ (Fin.castLE_injective (by decide : 18 ≤ 24)))
  apply top_unique
  rw [← ht, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  rw [grid i]
  exact L.mul_mem (L.mul_mem hz (pow_mem hx _)) (pow_mem hy _)

end
end Paper60.X0Aut.Grid96
