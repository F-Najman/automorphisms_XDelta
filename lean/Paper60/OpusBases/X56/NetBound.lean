import Paper60.OpusBases.X56.Kernel

/-! # The bound from the action on the net and its kernel -/

namespace Paper60.OpusBases.X56
open Matrix
set_option autoImplicit false

/-- The transformation of the parameter plane preserves the discriminant up to scale. -/
def PreservesDiscriminant (B : M3) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B *ᵥ t)).det = c * (net t).det

private theorem net_smul (c : ℂ) (t : V3) : net (c • t) = c • net t := by
  simp only [net, Pi.smul_apply, smul_add, smul_smul, smul_eq_mul]

private theorem preservesDiscriminant_of_net {A : M5} {B : M3}
    (hA : A.det ≠ 0) (h : ∀ t : V3, A.transpose * net t * A = net (B *ᵥ t)) :
    PreservesDiscriminant B := by
  refine ⟨A.det ^ 2, pow_ne_zero 2 hA, fun t => ?_⟩
  rw [← h t, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

private theorem exists_isometry_scale {A C : M5} {c : ℂ} (hC : C.det ≠ 0) (hc : c ≠ 0)
    (h : ∀ t : V3, A.transpose * net t * A = c • (C.transpose * net t * C)) :
    ∃ z : ℂ, z ≠ 0 ∧ Isometry (z • (A * C⁻¹)) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (n := 2) (by decide)
  have hz_ne : z ≠ 0 := by
    intro hzero
    simp [hzero] at hz
    exact hc hz.symm
  have hz_mul : z * z * c = 1 := by rw [← pow_two, hz, inv_mul_cancel₀ hc]
  have hC_inv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC)
  have hform {H : M5} (hH : A.transpose * H * A = c • (C.transpose * H * C)) :
      (z • (A * C⁻¹)).transpose * H * (z • (A * C⁻¹)) = H := by
    calc
      _ = (z * z) • ((C⁻¹).transpose * (A.transpose * H * A) * C⁻¹) := by
        simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, mul_assoc]
      _ = (z * z * c) • ((C⁻¹).transpose * (C.transpose * H * C) * C⁻¹) := by
        simp only [hH, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (C * C⁻¹).transpose * H * (C * C⁻¹) := by
        simp only [hz_mul, one_smul, Matrix.transpose_mul, mul_assoc]
      _ = H := by rw [hC_inv, Matrix.transpose_one, one_mul, mul_one]
  refine ⟨z, hz_ne, hform ?_, hform ?_, hform ?_⟩
  · simpa [net] using h ![1, 0, 0]
  · simpa [net] using h ![0, 1, 0]
  · simpa [net] using h ![0, 0, 1]

/-- A projectively faithful collection of invertible matrices preserving the net of X₀(56)
has at most sixteen elements if the discriminant action has at most two projectivities. -/
theorem card_le_sixteen (dl : M3 → Bool)
    (hdl : ∀ {B B' : M3}, B.det ≠ 0 → B'.det ≠ 0 →
      PreservesDiscriminant B → PreservesDiscriminant B' → dl B = dl B' →
      ∃ u : ℂ, u ≠ 0 ∧ B = u • B')
    {ι : Type*} [Finite ι] (A : ι → M5) (ha : ∀ i, (A i).det ≠ 0)
    (hfaith : ∀ i j, ∀ u : ℂ, u ≠ 0 → A i = u • A j → i = j)
    (hnet : ∀ i, ∃ B : M3, B.det ≠ 0 ∧ ∀ t : V3,
      (A i).transpose * net t * A i = net (B *ᵥ t)) : Nat.card ι ≤ 16 := by
  classical
  choose B hB hAction using hnet
  have hdisc (i : ι) : PreservesDiscriminant (B i) :=
    preservesDiscriminant_of_net (ha i) (hAction i)
  let label (i : ι) := dl (B i)
  let representative (b : Set.range label) : ι := Classical.choose b.property
  let r (i : ι) := representative ⟨label i, Set.mem_range_self i⟩
  have hRep (i : ι) : label (r i) = label i :=
    Classical.choose_spec (Set.mem_range_self (f := label) i)
  have hscaleExists (i : ι) : ∃ z : ℂ, z ≠ 0 ∧ Isometry (z • (A i * (A (r i))⁻¹)) := by
    obtain ⟨c, hc, hcs⟩ := hdl (hB i) (hB (r i)) (hdisc i) (hdisc (r i)) (hRep i).symm
    apply exists_isometry_scale (ha (r i)) hc
    intro t
    rw [hAction i, hAction (r i), hcs, Matrix.smul_mulVec, net_smul]
  choose z hz hIsometry using hscaleExists
  let combined (i : ι) : Bool × (Bool × (Bool × Bool)) :=
    (label i, kernelLabel (z i • (A i * (A (r i))⁻¹)))
  have hInjective : Function.Injective combined := by
    intro i j h
    have hl : label i = label j := congrArg Prod.fst h
    have hr : r i = r j := congrArg representative (Subtype.ext hl)
    obtain ⟨u, hu, hrel⟩ := scalar_of_kernelLabel_eq (hIsometry i) (hIsometry j)
      (congrArg Prod.snd h)
    have hInv : (A (r i))⁻¹ * A (r i) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ha (r i)))
    rw [← hr] at hrel
    have hscaled : z i • A i = (u * z j) • A j := by
      have hm := congrArg (fun M : M5 => M * A (r i)) hrel
      simpa only [Matrix.smul_mul, mul_assoc, hInv, mul_one, smul_smul] using hm
    refine hfaith i j ((z i)⁻¹ * (u * z j))
      (mul_ne_zero (inv_ne_zero (hz i)) (mul_ne_zero hu (hz j))) ?_
    calc
      A i = (z i)⁻¹ • (z i • A i) := by rw [smul_smul, inv_mul_cancel₀ (hz i), one_smul]
      _ = ((z i)⁻¹ * (u * z j)) • A j := by rw [hscaled, smul_smul]
  refine (Nat.card_le_card_of_injective combined hInjective).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
  decide

end Paper60.OpusBases.X56
