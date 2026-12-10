import Paper60.Level63UpperAxes

/-! The projective symmetry bound for the explicit net in Table 8.11. -/

namespace Paper60.Level63.UpperNet

open Matrix
open scoped MatrixGroups

private abbrev GL5 := GL (Fin 5) ℂ

private abbrev Mat5 := Matrix (Fin 5) (Fin 5) ℂ

private theorem stabilizes_one (r : ℂ) : NetStabilizes r (1 : GL5) := by
  intro a b c
  exact ⟨a,b,c,by simp⟩

private theorem stabilizes_mul {r : ℂ} {U V : GL5} (hU : NetStabilizes r U)
    (hV : NetStabilizes r V) : NetStabilizes r (U*V) := by
  intro a b c
  obtain ⟨d,e,f,h⟩ := hU a b c
  obtain ⟨g,i,j,h'⟩ := hV d e f
  refine ⟨g,i,j,?_⟩
  change (((U : Mat5) * (V : Mat5)).transpose * symmetricNet r a b c *
    ((U : Mat5) * (V : Mat5))) = _
  rw [Matrix.transpose_mul]
  simp only [mul_assoc] at h h' ⊢
  rw [← h', ← h]
  simp only [mul_assoc]

/-- The ambient invertible transformations stabilizing the symmetric net. -/
def linearStabilizer (r : ℂ) : Subgroup GL5 where
  carrier := {U | NetStabilizes r U ∧ NetStabilizes r U⁻¹}
  one_mem' := ⟨stabilizes_one r, by simpa using stabilizes_one r⟩
  mul_mem' {U V} hU hV :=
    ⟨stabilizes_mul hU.1 hV.1, by simpa only [_root_.mul_inv_rev] using stabilizes_mul hV.2 hU.2⟩
  inv_mem' {U} hU := ⟨hU.2, by simpa using hU.1⟩

private def pgl (r : ℂ) : linearStabilizer r →* PGL(5, ℂ) :=
  ProjGenLinGroup.mk.comp (linearStabilizer r).subtype

/-- The stabilizer of the explicit net in the ambient projective matrix group. -/
def projectiveStabilizer (r : ℂ) : Subgroup PGL(5, ℂ) := (pgl r).range

private def eAxis (i : Fin 3) : Coordinates := Pi.single (top i) 1

private theorem eAxis_scalar_unique {i j : Fin 3} {s t : ℂ} (hs : s ≠ 0)
    (h : s • eAxis i = t • eAxis j) : i = j := by
  by_contra hne
  have hh : top i ≠ top j := by
    intro he
    apply hne
    exact Fin.ext (congrArg (fun x : Fin 5 => x.val) he)
  have he := congrFun h (top i)
  apply hs
  simpa [eAxis, Pi.smul_apply, Pi.single_eq_of_ne hh] using he

private noncomputable def axisPerm {r : ℂ} (hr : r^2 = -r-1) (u : linearStabilizer r) :
    Equiv.Perm (Fin 3) := (netStabilizes_permutes_axes hr u.property.1).choose

private theorem axisPerm_spec {r : ℂ} (hr : r^2 = -r-1) (u : linearStabilizer r) (i : Fin 3) :
    ∃ t : ℂ, t ≠ 0 ∧ (u.val : Mat5).mulVec (eAxis i) = t • eAxis (axisPerm hr u i) :=
  (netStabilizes_permutes_axes hr u.property.1).choose_spec i

private noncomputable def axisHom {r : ℂ} (hr : r^2 = -r-1) :
    linearStabilizer r →* Equiv.Perm (Fin 3) where
  toFun := axisPerm hr
  map_one' := by
    ext i
    obtain ⟨t, ht, he⟩ := axisPerm_spec hr 1 i
    apply congrArg Fin.val
    apply eAxis_scalar_unique ht (t := 1)
    simpa using he.symm
  map_mul' u v := by
    ext i
    obtain ⟨tu, htu, hu⟩ := axisPerm_spec hr u (axisPerm hr v i)
    obtain ⟨tv, htv, hv⟩ := axisPerm_spec hr v i
    obtain ⟨t, ht, h⟩ := axisPerm_spec hr (u*v) i
    have hc : (u.val : Mat5).mulVec ((v.val : Mat5).mulVec (eAxis i)) =
        (tv*tu) • eAxis (axisPerm hr u (axisPerm hr v i)) := by
      rw [hv, Matrix.mulVec_smul, hu, smul_smul]
    rw [Matrix.mulVec_mulVec] at hc
    exact congrArg Fin.val (eAxis_scalar_unique ht (h.symm.trans hc))

private theorem pgl_ker_le {r : ℂ} (hr : r^2 = -r-1) : (pgl r).ker ≤ (axisHom hr).ker := by
  intro U hU
  have h : ProjGenLinGroup.mk U.val = ProjGenLinGroup.mk (1 : GL5) := hU
  obtain ⟨c, hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h.symm
  rw [one_mul] at hc
  change axisPerm hr U = 1
  ext i
  obtain ⟨t, ht, he⟩ := axisPerm_spec hr U i
  apply congrArg Fin.val
  apply eAxis_scalar_unique ht (t := (c : ℂ))
  rw [← he, ← hc, GeneralLinearGroup.coe_scalar]
  ext j
  by_cases hj : j = top i <;> simp [Matrix.scalar, eAxis, Pi.smul_apply, hj]

private noncomputable def projectiveAxisHom {r : ℂ} (hr : r^2 = -r-1) :
    (linearStabilizer r ⧸ (pgl r).ker) →* Equiv.Perm (Fin 3) :=
  QuotientGroup.lift _ (axisHom hr) (pgl_ker_le hr)

private theorem rescale_net (r a b c : ℂ) (hr : r^2 = -r-1) :
    let D : Mat5 := diagonal (![1,-r-1,r,1,1] : Fin 5 → ℂ)
    D.transpose * blockNet r a b c * D = symmetricNet r a b c := by
  intro D
  rw [← net_to_blocks r a b c hr, ← net_to_symmetric_blocks r a b c hr]
  change D.transpose * ((blockBasis r).transpose * net a b c * blockBasis r) * D =
    (blockBasis r * D).transpose * net a b c * (blockBasis r * D)
  rw [Matrix.transpose_mul]
  simp only [mul_assoc]

private theorem isUnit_rescale {r : ℂ} (hr : r^2 = -r-1) :
    IsUnit (diagonal (![1,-r-1,r,1,1] : Fin 5 → ℂ) : Mat5) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_diagonal]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have h0 : r ≠ 0 := by intro h; norm_num [h] at hr
  have h1 : -r-1 ≠ 0 := by
    intro h
    rw [h] at hr
    have hr0 : r = 0 := by simpa using hr
    exact h0 hr0
  fin_cases i <;> simp [h0, h1]

private theorem scalar_unit_mul (c : ℂˣ) (u : GL5) :
    (↑(GeneralLinearGroup.scalar (Fin 5) c * u) : Mat5) = (c : ℂ) • (u : Mat5) := by
  ext i j
  simp [GeneralLinearGroup.coe_scalar, Matrix.scalar, Matrix.diagonal_mul]

private theorem kernel_normalization {r : ℂ} (hr : r^2 = -r-1)
    (D : GL5) (hD : (D : Mat5) = diagonal (![1,-r-1,r,1,1] : Fin 5 → ℂ))
    (x : (projectiveAxisHom hr).ker) :
    ∃ v : BasedNetIsometry r,
      (QuotientGroup.quotientKerEquivRange (pgl r) x.val).val =
        ProjGenLinGroup.mk (D⁻¹ * v.val * D) := by
  obtain ⟨U, hU⟩ := QuotientGroup.mk_surjective x.val
  have hp : axisPerm hr U = 1 := by
    have h := x.property
    change projectiveAxisHom hr x.val = 1 at h
    rwa [← hU] at h
  have hfix i : ∃ t : ℂ, t ≠ 0 ∧ (U.val : Mat5).mulVec (eAxis i) = t • eAxis i := by
    obtain ⟨t, ht, he⟩ := axisPerm_spec hr U i
    exact ⟨t, ht, by simpa [hp] using he⟩
  choose d hd he using hfix
  have hsc := fixes_axes_acts_scalar hr U.property.1 d hd he
  let c := Units.mk0 ((d 0)⁻¹) (inv_ne_zero (hd 0))
  let V := GeneralLinearGroup.scalar (Fin 5) c * U.val
  let W := D * V * D⁻¹
  have hV : (V : Mat5) = ((d 0)⁻¹) • (U.val : Mat5) := scalar_unit_mul c U.val
  have hV00 : (V : Mat5) 0 0 = 1 := by
    have h := congrFun (he 0) 0
    rw [eAxis, Matrix.mulVec_single_one] at h
    have hd00 : (U.val : Mat5) 0 0 = d 0 := by simpa [top, eAxis, Matrix.col] using h
    rw [hV, Matrix.smul_apply, smul_eq_mul, hd00, inv_mul_cancel₀ (hd 0)]
  have heV (a b c' : ℂ) : (V : Mat5).transpose * symmetricNet r a b c' * V =
      symmetricNet r a b c' := by
    rw [hV, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hsc,
      smul_smul, smul_smul]
    have h : (d 0)⁻¹ * (d 0)⁻¹ * (d 0)^2 = 1 := by
      field_simp [hd 0]
    rw [h, one_smul]
  have hDi : (D⁻¹ : GL5).val = diagonal (fun i => ((![1,-r-1,r,1,1] : Fin 5 → ℂ) i)⁻¹) := by
    apply (show IsUnit (D : Mat5) from D.isUnit).mul_left_cancel
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, hD, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    symm
    apply mul_inv_cancel₀
    intro hh
    have hz : (diagonal (![1,-r-1,r,1,1] : Fin 5 → ℂ) : Mat5).det = 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hh
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rescale hr)).ne_zero hz
  have hW00 : (W : Mat5) 0 0 = 1 := by
    change (((D : Mat5) * (V : Mat5)) * (D⁻¹ : GL5).val) 0 0 = _
    rw [hDi, hD, Matrix.mul_diagonal, Matrix.diagonal_mul, hV00]
    simp
  have hW (a b c' : ℂ) : (W : Mat5).transpose * blockNet r a b c' * W =
      blockNet r a b c' := by
    let B := blockNet r a b c'
    let DD : Mat5 := D
    let DI : Mat5 := ↑D⁻¹
    let VV : Mat5 := V
    have hmul : DD * DI = 1 := by
      change (↑(D * D⁻¹) : Mat5) = 1
      simp
    have hmut : DI.transpose * DD.transpose = 1 := by
      rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
    have hB : DD.transpose * B * DD = symmetricNet r a b c' := by
      change (D : Mat5).transpose * B * D = _
      rw [hD]
      exact rescale_net r a b c' hr
    have e : VV.transpose * (DD.transpose * B * DD) * VV = DD.transpose * B * DD := by
      rw [hB]
      exact heV a b c'
    change ((DD * VV) * DI).transpose * B * ((DD * VV) * DI) = B
    calc
      _ = DI.transpose * (VV.transpose * (DD.transpose * B * DD) * VV) * DI := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = DI.transpose * (DD.transpose * B * DD) * DI := by rw [e]
      _ = (DI.transpose * DD.transpose) * B * (DD * DI) := by simp only [mul_assoc]
      _ = B := by rw [hmut, hmul, one_mul, mul_one]
  let w : BasedNetIsometry r := ⟨W, hW00, hW⟩
  refine ⟨w, ?_⟩
  rw [← hU]
  change ProjGenLinGroup.mk U.val = ProjGenLinGroup.mk (D⁻¹ * (D * V * D⁻¹) * D)
  have hv : D⁻¹ * (D * V * D⁻¹) * D = V := by group
  rw [hv, show V = GeneralLinearGroup.scalar (Fin 5) c * U.val from rfl, map_mul,
    ProjGenLinGroup.mk_scalar, one_mul]

/-- The explicit model's net has at most 48 projective symmetries. -/
theorem projectiveStabilizer_card_le {r : ℂ} (hr : r^2 = -r-1) :
    Nat.card (projectiveStabilizer r) ≤ 48 := by
  classical
  obtain ⟨D, hD⟩ := isUnit_rescale hr
  choose f hf using kernel_normalization hr D hD
  have hI : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply (QuotientGroup.quotientKerEquivRange (pgl r)).injective
    apply Subtype.ext
    rw [hf x, hf y, he]
  have : Finite (BasedNetIsometry r) :=
    Nat.finite_of_card_ne_zero (by rw [basedNetIsometry_card hr]; decide)
  have hk := Nat.card_le_card_of_injective f hI
  rw [basedNetIsometry_card hr] at hk
  let ϕ := projectiveAxisHom hr
  have hh := ϕ.ker.card_mul_index
  rw [Subgroup.index_ker] at hh
  have hp : Nat.card ϕ.range ≤ 6 := by
    have h := Nat.card_le_card_of_injective ((ϕ.range).subtype) Subtype.coe_injective
    simpa [Nat.card_eq_fintype_card, Fintype.card_perm, show Nat.factorial 3 = 6 by decide] using h
  have hc := Nat.card_congr (QuotientGroup.quotientKerEquivRange (pgl r)).toEquiv
  change Nat.card (linearStabilizer r ⧸ (pgl r).ker) = Nat.card (projectiveStabilizer r) at hc
  rw [← hc, ← hh]
  exact (Nat.mul_le_mul hk hp).trans (by decide)

private def cyclePerm : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1

private def swapPerm : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private theorem allPerms :
    ∀ π : Equiv.Perm (Fin 3), ∃ (i : Fin 3) (j : Fin 2),
      π = cyclePerm ^ i.val * swapPerm ^ j.val := by decide +kernel

private def cycleUnit (r : ℂ) (hr : r^2 = -r-1) : GL5 :=
  ⟨lineCycle r, lineCycle r ^ 2,
    (pow_succ' _ 2).symm.trans (lineCycle_cube r hr),
    (pow_succ _ 2).symm.trans (lineCycle_cube r hr)⟩

private noncomputable def swapUnit (r : ℂ) (hr : r^2 = -r-1) : GL5 :=
  ⟨lineSwap r, lineSwap r, (pow_two _).symm.trans (lineSwap_sq r hr),
    (pow_two _).symm.trans (lineSwap_sq r hr)⟩

private def cycleStab {r : ℂ} (hr : r^2 = -r-1) : linearStabilizer r := by
  let Z := cycleUnit r hr
  have h : NetStabilizes r Z := fun a b c =>
    ⟨r*a, (-r-1)*b, c, lineCycle_acts r a b c hr⟩
  have hinv : Z⁻¹ = Z*Z := by
    apply Units.ext
    change lineCycle r ^ 2 = lineCycle r * lineCycle r
    rw [pow_two]
  exact ⟨Z,h,hinv.symm ▸ stabilizes_mul h h⟩

private noncomputable def swapStab {r : ℂ} (hr : r^2 = -r-1) : linearStabilizer r := by
  let Z := swapUnit r hr
  have h : NetStabilizes r Z := fun a b c => ⟨b,a,c,lineSwap_acts r a b c hr⟩
  have hinv : Z⁻¹ = Z := by
    apply Units.ext
    rfl
  exact ⟨Z,h,hinv.symm ▸ h⟩

private theorem axisHom_cycle {r : ℂ} (hr : r^2 = -r-1) :
    axisHom hr (cycleStab hr) = cyclePerm := by
  ext i
  apply congrArg Fin.val
  obtain ⟨t, ht, he⟩ := axisPerm_spec hr (cycleStab hr) i
  change axisPerm hr (cycleStab hr) i = cyclePerm i
  apply eAxis_scalar_unique ht (t := 1)
  rw [← he, one_smul]
  change (lineCycle r).mulVec (eAxis i) = eAxis (cyclePerm i)
  unfold eAxis
  rw [Matrix.mulVec_single_one]
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [lineCycle, Matrix.col, cyclePerm, top, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

private theorem axisHom_swap {r : ℂ} (hr : r^2 = -r-1) :
    axisHom hr (swapStab hr) = swapPerm := by
  ext i
  apply congrArg Fin.val
  obtain ⟨t, ht, he⟩ := axisPerm_spec hr (swapStab hr) i
  change axisPerm hr (swapStab hr) i = swapPerm i
  apply eAxis_scalar_unique ht (t := 1)
  rw [← he, one_smul]
  change (lineSwap r).mulVec (eAxis i) = eAxis (swapPerm i)
  unfold eAxis
  rw [Matrix.mulVec_single_one]
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [lineSwap, Matrix.col, swapPerm, top, Equiv.swap_apply_def]

private theorem projectiveAxisHom_surjective {r : ℂ} (hr : r^2 = -r-1) :
    Function.Surjective (projectiveAxisHom hr) := by
  intro π
  obtain ⟨i,j,rfl⟩ := allPerms π
  refine ⟨QuotientGroup.mk (cycleStab hr ^ i.val * swapStab hr ^ j.val), ?_⟩
  change axisHom hr (cycleStab hr ^ i.val * swapStab hr ^ j.val) = _
  rw [map_mul, map_pow, map_pow, axisHom_cycle, axisHom_swap]

private def basedToStab {r : ℂ} (hr : r^2 = -r-1) (v : BasedNetIsometry r) :
    linearStabilizer r := by
  let V : Mat5 := v.val
  let d : Fin 5 → ℂ := fun i => V i i
  let D : Mat5 := diagonal (![1,-r-1,r,1,1] : Fin 5 → ℂ)
  have hvdiag : V = diagonal d := isometry_diagonal hr v
  have hvunit : v.val * v.val = 1 := by
    apply Units.ext
    change V*V=1
    rw [hvdiag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact (pow_two (d i)).symm.trans (sq_eq_one_iff.mpr (diag_sign hr v i))
  have hvComm : D * V = V * D := by
    rw [hvdiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hsv : NetStabilizes r v.val := by
    intro a b c
    let B := blockNet r a b c
    have h : D.transpose * B * D = symmetricNet r a b c := rescale_net r a b c hr
    refine ⟨a,b,c,?_⟩
    change V.transpose * symmetricNet r a b c * V = _
    rw [← h]
    calc
      _ = (D*V).transpose * B * (D*V) := by simp only [Matrix.transpose_mul, mul_assoc]
      _ = (V*D).transpose * B * (V*D) := by rw [hvComm]
      _ = D.transpose * (V.transpose * B * V) * D := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = D.transpose * B * D := by rw [v.property.2 a b c]
  have hi : v.val⁻¹ = v.val := inv_eq_of_mul_eq_one_left hvunit
  exact ⟨v.val,hsv,hi.symm ▸ hsv⟩

private theorem based_axisHom {r : ℂ} (hr : r^2 = -r-1) (v : BasedNetIsometry r) :
    axisHom hr (basedToStab hr v) = 1 := by
  ext i
  apply congrArg Fin.val
  obtain ⟨t, ht, he⟩ := axisPerm_spec hr (basedToStab hr v) i
  change axisPerm hr (basedToStab hr v) i = i
  apply eAxis_scalar_unique ht (t := (v.val : Mat5) (top i) (top i))
  rw [← he]
  change (v.val : Mat5).mulVec (eAxis i) = _
  have h := isometry_diagonal hr v
  conv_lhs => rw [h]
  unfold eAxis
  rw [Matrix.mulVec_single_one]
  ext j
  by_cases hj : j = top i <;> simp [Matrix.col, Matrix.diagonal, hj]

private def basedToKernel {r : ℂ} (hr : r^2 = -r-1) (v : BasedNetIsometry r) :
    (projectiveAxisHom hr).ker :=
  ⟨QuotientGroup.mk (basedToStab hr v), based_axisHom hr v⟩

private theorem basedToKernel_injective {r : ℂ} (hr : r^2 = -r-1) :
    Function.Injective (basedToKernel hr) := by
  intro u v h
  have h' := congrArg (fun z : (projectiveAxisHom hr).ker =>
    (QuotientGroup.quotientKerEquivRange (pgl r) z.val).val) h
  change ProjGenLinGroup.mk u.val = ProjGenLinGroup.mk v.val at h'
  obtain ⟨t, ht⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp h'
  have he := congrArg (fun g : GL5 => (g : Mat5) 0 0) ht
  change ((u.val : Mat5) * (GeneralLinearGroup.scalar (Fin 5) t : Mat5)) 0 0 =
    (v.val : Mat5) 0 0 at he
  rw [GeneralLinearGroup.coe_scalar] at he
  change ((u.val : Mat5) * (diagonal (fun _ => (t : ℂ)) : Mat5)) 0 0 =
    (v.val : Mat5) 0 0 at he
  rw [Matrix.mul_diagonal, u.property.1, v.property.1, one_mul] at he
  have ht1 : t = 1 := Units.ext he
  apply Subtype.ext
  simpa [ht1] using ht

/-- All 48 projective symmetries of the explicit net are accounted for. -/
theorem projectiveStabilizer_card {r : ℂ} (hr : r^2 = -r-1) :
    Nat.card (projectiveStabilizer r) = 48 := by
  apply le_antisymm (projectiveStabilizer_card_le hr)
  obtain ⟨D,hD⟩ := isUnit_rescale hr
  choose f hf using kernel_normalization hr D hD
  have hI : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply (QuotientGroup.quotientKerEquivRange (pgl r)).injective
    apply Subtype.ext
    rw [hf x, hf y, he]
  have : Finite (BasedNetIsometry r) :=
    Nat.finite_of_card_ne_zero (by rw [basedNetIsometry_card hr]; decide)
  have : Finite (projectiveAxisHom hr).ker := Finite.of_injective f hI
  have hk := Nat.card_le_card_of_injective (basedToKernel hr) (basedToKernel_injective hr)
  rw [basedNetIsometry_card hr] at hk
  let ϕ := projectiveAxisHom hr
  have hh := ϕ.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (projectiveAxisHom_surjective hr),
    Subgroup.card_top] at hh
  have hp : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    decide
  rw [hp] at hh
  have hc := Nat.card_congr (QuotientGroup.quotientKerEquivRange (pgl r)).toEquiv
  change Nat.card (linearStabilizer r ⧸ (pgl r).ker) = Nat.card (projectiveStabilizer r) at hc
  rw [← hc, ← hh]
  exact Nat.mul_le_mul_right 6 hk

/-- A primitive cube root of unity for the block basis over the complex numbers. -/
noncomputable def cubeRoot : ℂ :=
  (HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ 3).choose

theorem cubeRoot_sq : cubeRoot^2 = -cubeRoot-1 := by
  have hp : IsPrimitiveRoot cubeRoot 3 :=
    (HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ 3).choose_spec
  have hc : (cubeRoot - 1) * (cubeRoot^2 + cubeRoot + 1) = 0 := by
    calc
      _ = cubeRoot^3 - 1 := by ring
      _ = 0 := by rw [hp.pow_eq_one, sub_self]
  have h := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr (hp.ne_one (by decide)))
  linear_combination h

theorem archivalNet_projectiveStabilizer_card :
    Nat.card (projectiveStabilizer cubeRoot) = 48 :=
  projectiveStabilizer_card cubeRoot_sq

end Paper60.Level63.UpperNet
