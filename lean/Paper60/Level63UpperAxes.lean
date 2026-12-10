import Paper60.Level63UpperNet

namespace Paper60.Level63.UpperNet

open Matrix

abbrev Coordinates := Fin 5 → ℂ

/-- All values obtained by applying the forms of the net to the given vector
are proportional to a single vector. -/
def NetRankOne (r : ℂ) (v : Coordinates) : Prop :=
  ∃ w : Coordinates, ∀ a b c : ℂ, ∃ t : ℂ, (symmetricNet r a b c).mulVec v = t • w

private theorem mulVec_symmetricNet (r a b c : ℂ) (v : Coordinates) :
    (symmetricNet r a b c).mulVec v =
      ![-6*(a+b+c)*v 0, -6*(r*a+(-r-1)*b+c)*v 1, -6*((-r-1)*a+r*b+c)*v 2,
        2*b*v 3+2*c*v 4, 2*c*v 3-6*a*v 4] := by
  ext i
  fin_cases i <;>
    simp [symmetricNet, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

private theorem netRankOne_proportional {r : ℂ} {v : Coordinates} (h : NetRankOne r v)
    (a b c d e f : ℂ) (i j : Fin 5) :
    (symmetricNet r a b c).mulVec v i * (symmetricNet r d e f).mulVec v j =
      (symmetricNet r a b c).mulVec v j * (symmetricNet r d e f).mulVec v i := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨s, hs⟩ := hw a b c
  obtain ⟨t, ht⟩ := hw d e f
  rw [hs, ht]
  simp [Pi.smul_apply]
  ring

private theorem bottom_zero {r : ℂ} {v : Coordinates} (h : NetRankOne r v) :
    v 3 = 0 ∧ v 4 = 0 := by
  have h4 : v 4 = 0 := by
    simpa [mulVec_symmetricNet] using netRankOne_proportional h 1 0 0 0 0 1 3 4
  have h3 : v 3 = 0 := by
    simpa [mulVec_symmetricNet, h4] using netRankOne_proportional h 0 1 0 0 0 1 3 4
  exact ⟨h3, h4⟩

def top (i : Fin 3) : Fin 5 := i.castAdd 2

private def weightsTop (r : ℂ) : Fin 3 → ℂ := ![1, r, -r-1]

private theorem weightsTop_injective {r : ℂ} (hr : r^2 = -r-1) :
    Function.Injective (weightsTop r) := by
  intro i j h
  have h1 : r ≠ 1 := by intro he; norm_num [he] at hr
  have h2 : r ≠ -2 := by intro he; norm_num [he] at hr
  have h3 : r ≠ -(1/2 : ℂ) := by intro he; norm_num [he] at hr
  fin_cases i <;> fin_cases j <;> simp [weightsTop] at h
  all_goals
    first
    | rfl
    | exact (h1 h).elim
    | exact (h1 h.symm).elim
    | (exfalso; apply h2; linear_combination h)
    | (exfalso; apply h2; linear_combination -h)
    | (exfalso; apply h3; linear_combination (1/2 : ℂ) * h)
    | (exfalso; apply h3; linear_combination (-1/2 : ℂ) * h)

private theorem pair_top_zero {r : ℂ} (hr : r^2 = -r-1) {v : Coordinates}
    (h : NetRankOne r v) (i j : Fin 3) (hne : i ≠ j) :
    v (top i) = 0 ∨ v (top j) = 0 := by
  have p := netRankOne_proportional h 1 0 0 0 0 1 (top i) (top j)
  have hc (k : Fin 3) : (symmetricNet r 0 0 1).mulVec v (top k) = -6 * v (top k) := by
    fin_cases k <;> simp [top, mulVec_symmetricNet]
  have ha (k : Fin 3) :
      (symmetricNet r 1 0 0).mulVec v (top k) = -6 * weightsTop r k * v (top k) := by
    fin_cases k <;> simp [top, mulVec_symmetricNet, weightsTop]
  rw [ha, ha, hc, hc] at p
  have pe : (weightsTop r i - weightsTop r j) * (v (top i) * v (top j)) = 0 := by
    linear_combination (1/36 : ℂ) * p
  have hcoef : weightsTop r i - weightsTop r j ≠ 0 :=
    sub_ne_zero.mpr ((weightsTop_injective hr).ne hne)
  exact mul_eq_zero.mp ((mul_eq_zero.mp pe).resolve_left hcoef)

/-- The three one-dimensional blocks are characterized intrinsically by the
rank of the net evaluated on a nonzero vector. -/
theorem netRankOne_eq_axis {r : ℂ} (hr : r^2 = -r-1) {v : Coordinates}
    (hne : v ≠ 0) (h : NetRankOne r v) :
    ∃ i : Fin 3, v (top i) ≠ 0 ∧ ∀ j : Fin 5, j ≠ top i → v j = 0 := by
  obtain ⟨h3, h4⟩ := bottom_zero h
  have htop : ∃ i : Fin 3, v (top i) ≠ 0 := by
    by_contra! hz
    apply hne
    funext j
    fin_cases j
    · exact hz 0
    · exact hz 1
    · exact hz 2
    · exact h3
    · exact h4
  obtain ⟨i, hi⟩ := htop
  refine ⟨i, hi, ?_⟩
  have hout (j : Fin 3) (hne : top j ≠ top i) : v (top j) = 0 :=
    (pair_top_zero hr h i j (fun e => hne (congrArg top e.symm))).resolve_left hi
  intro j hj
  fin_cases j
  · exact hout 0 hj
  · exact hout 1 hj
  · exact hout 2 hj
  · exact h3
  · exact h4

/-- An invertible ambient matrix carrying each form of the net to a form in the net. -/
def NetStabilizes (r : ℂ) (U : (Matrix (Fin 5) (Fin 5) ℂ)ˣ) : Prop :=
  ∀ a b c : ℂ, ∃ d e f : ℂ,
    (U : Matrix (Fin 5) (Fin 5) ℂ).transpose * symmetricNet r a b c * U =
      symmetricNet r d e f

theorem NetRankOne.mulVec {r : ℂ} {v : Coordinates}
    {U : (Matrix (Fin 5) (Fin 5) ℂ)ˣ}
    (hv : NetRankOne r v) (hU : NetStabilizes r U) :
    NetRankOne r ((U : Matrix (Fin 5) (Fin 5) ℂ).mulVec v) := by
  let A : Matrix (Fin 5) (Fin 5) ℂ := U
  let B : Matrix (Fin 5) (Fin 5) ℂ := ↑U⁻¹
  have hInv : B.transpose * A.transpose = 1 := by
    rw [← Matrix.transpose_mul]
    change (↑(U * U⁻¹) : Matrix (Fin 5) (Fin 5) ℂ).transpose = 1
    simp
  obtain ⟨w, hw⟩ := hv
  refine ⟨B.transpose.mulVec w, fun a b c => ?_⟩
  obtain ⟨d, e, f, h⟩ := hU a b c
  obtain ⟨t, ht⟩ := hw d e f
  refine ⟨t, ?_⟩
  have hmat : symmetricNet r a b c * A = B.transpose * symmetricNet r d e f := by
    rw [← h]
    change symmetricNet r a b c * A =
      B.transpose * (A.transpose * symmetricNet r a b c * A)
    rw [← mul_assoc, ← mul_assoc B.transpose A.transpose, hInv, one_mul]
  change (symmetricNet r a b c).mulVec (A.mulVec v) = _
  rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul]

private def axisVector (i : Fin 3) : Coordinates := Pi.single (top i) 1

private theorem top_injective : Function.Injective top := fun _ _ h => Fin.ext (congrArg (fun j : Fin 5 => j.val) h)

private theorem axisVector_ne_zero (i : Fin 3) : axisVector i ≠ 0 := by
  intro hi
  have h := congrFun hi (top i)
  simp [axisVector] at h

private theorem netRankOne_axisVector (r : ℂ) (i : Fin 3) : NetRankOne r (axisVector i) := by
  refine ⟨axisVector i, fun a b c => ⟨symmetricNet r a b c (top i) (top i), ?_⟩⟩
  rw [axisVector, Matrix.mulVec_single_one]
  ext j
  fin_cases i <;> fin_cases j <;> simp [top, Matrix.col, symmetricNet]

/-- Every symmetry of the net permutes the three distinguished ambient axes. -/
theorem netStabilizes_permutes_axes {r : ℂ} (hr : r^2 = -r-1)
    {U : (Matrix (Fin 5) (Fin 5) ℂ)ˣ} (hU : NetStabilizes r U) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i : Fin 3, ∃ t : ℂ, t ≠ 0 ∧
      (U : Matrix (Fin 5) (Fin 5) ℂ).mulVec (Pi.single (top i) 1) =
        t • Pi.single (top (π i)) 1 := by
  classical
  let A : Matrix (Fin 5) (Fin 5) ℂ := U
  let B : Matrix (Fin 5) (Fin 5) ℂ := ↑U⁻¹
  have hBA : B * A = 1 := by
    change (↑(U⁻¹ * U) : Matrix (Fin 5) (Fin 5) ℂ) = 1
    simp
  have hAxis i : ∃ j : Fin 3, ∃ t : ℂ, t ≠ 0 ∧
      A.mulVec (axisVector i) = t • axisVector j := by
    have hray := (netRankOne_axisVector r i).mulVec hU
    have hne : A.mulVec (axisVector i) ≠ 0 := by
      intro he
      apply axisVector_ne_zero i
      simpa [Matrix.mulVec_mulVec, hBA] using congrArg B.mulVec he
    obtain ⟨j, hj, hj'⟩ := netRankOne_eq_axis hr hne hray
    refine ⟨j, A.mulVec (axisVector i) (top j), hj, ?_⟩
    ext k
    by_cases hk : k = top j
    · simp [axisVector, hk]
    · simpa only [Pi.smul_apply, axisVector, Pi.single_eq_of_ne hk, smul_zero] using hj' k hk
  choose perm coeff hzero heq using hAxis
  have hI : Function.Injective perm := by
    intro i j hij
    by_contra hne
    have hmul : A.mulVec (axisVector i) =
        (coeff i / coeff j) • A.mulVec (axisVector j) := by
      rw [heq i, heq j, hij, smul_smul, div_mul_cancel₀ _ (hzero j)]
    have he := congrArg B.mulVec hmul
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBA,
      Matrix.one_mulVec, Matrix.one_mulVec] at he
    have hval := congrFun he (top i)
    simp [axisVector, Pi.single_eq_of_ne (top_injective.ne hne)] at hval
  exact ⟨Equiv.ofBijective perm ⟨hI, Finite.surjective_of_injective hI⟩,
    fun i => ⟨coeff i, hzero i, heq i⟩⟩

private def lineCoords (r a b c : ℂ) : Fin 3 → ℂ :=
  ![a+b+c, r*a+(-r-1)*b+c, (-r-1)*a+r*b+c]

private noncomputable def decode (r : ℂ) (v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![(v 0+(-r-1)*v 1+r*v 2)/3, (v 0+r*v 1+(-r-1)*v 2)/3,
    (v 0+v 1+v 2)/3]

private theorem decode_left (r a b c : ℂ) (hr : r^2 = -r-1) :
    decode r (lineCoords r a b c) = ![a,b,c] := by
  funext i
  fin_cases i <;> simp [decode, lineCoords]
  all_goals ring_nf <;> simp only [hr] <;> ring

private theorem decode_right (r : ℂ) (hr : r^2 = -r-1) (v : Fin 3 → ℂ) :
    lineCoords r (decode r v 0) (decode r v 1) (decode r v 2) = v := by
  funext i
  fin_cases i <;> simp [decode, lineCoords]
  all_goals ring_nf <;> simp only [hr] <;> ring

private def symConic (v : Fin 3 → ℂ) : ℂ :=
  4*(v 0^2+v 1^2+v 2^2)-v 0*v 1-v 0*v 2-v 1*v 2

private theorem symConic_eq (r a b c : ℂ) (hr : r^2 = -r-1) :
    symConic (lineCoords r a b c) = 9*(3*a*b+c^2) := by
  simp [symConic, lineCoords]
  ring_nf
  simp only [hr]
  ring

private theorem symConic_scale_eq {s : Fin 3 → ℂ} {m : ℂ}
    (hs : ∀ i, s i ≠ 0) (h : ∀ v, symConic (s * v) = m * symConic v) :
    s 0 = s 1 ∧ s 0 = s 2 := by
  have ha := h ![1,0,0]
  have hb := h ![0,1,0]
  have hc := h ![0,0,1]
  have hab := h ![1,1,0]
  have hac := h ![1,0,1]
  have hbc := h ![0,1,1]
  simp [symConic] at ha hb hc hab hac hbc
  have h01 : s 0*s 1=m := by linear_combination ha + hb - hab
  have h02 : s 0*s 2=m := by linear_combination ha + hc - hac
  have h12 : s 1*s 2=m := by linear_combination hb + hc - hbc
  have h01' : s 0 = s 1 := mul_right_cancel₀ (hs 2) (h02.trans h12.symm)
  exact ⟨h01', h01'.trans (mul_left_cancel₀ (hs 0) (h01.trans h02.symm))⟩

private def bottom (i : Fin 2) : Fin 5 := i.natAdd 3

private def lastBlock (A : Matrix (Fin 5) (Fin 5) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A.submatrix bottom bottom

private theorem det_lastBlock (r a b c : ℂ) :
    (lastBlock (symmetricNet r a b c)).det = -4 * (3*a*b+c^2) := by
  rw [Matrix.det_fin_two]
  simp [lastBlock, bottom, symmetricNet]
  ring

private theorem net_row_top (r a b c : ℂ) (i : Fin 3) (j : Fin 5) :
    symmetricNet r a b c (top i) j =
      if j = top i then -6 * lineCoords r a b c i else 0 := by
  fin_cases i <;> fin_cases j <;> simp [top, symmetricNet, lineCoords]

/-- A symmetry fixing each of the three axes acts by one common scalar on the
entire net. The scalar is the square of its coefficient on the first axis. -/
theorem fixes_axes_acts_scalar {r : ℂ} (hr : r^2 = -r-1)
    {U : (Matrix (Fin 5) (Fin 5) ℂ)ˣ} (hU : NetStabilizes r U)
    (d : Fin 3 → ℂ) (hd : ∀ i, d i ≠ 0)
    (hfix : ∀ i, (U : Matrix (Fin 5) (Fin 5) ℂ).mulVec (Pi.single (top i) 1) =
      d i • Pi.single (top i) 1) :
    ∀ a b c, (U : Matrix (Fin 5) (Fin 5) ℂ).transpose * symmetricNet r a b c * U =
      (d 0)^2 • symmetricNet r a b c := by
  classical
  let A : Matrix (Fin 5) (Fin 5) ℂ := U
  have hcol (i : Fin 3) (j : Fin 5) :
      A j (top i) = if j = top i then d i else 0 := by
    have h := congrFun (hfix i) j
    rw [Matrix.mulVec_single_one] at h
    change A j (top i) = _ at h
    simpa [Pi.smul_apply, Pi.single_apply, smul_ite] using h
  have hrowConj (a b c : ℂ) (i : Fin 3) (j : Fin 5) :
      (A.transpose * symmetricNet r a b c * A) (top i) j =
        (d i * (-6 * lineCoords r a b c i)) * A (top i) j := by
    have h' (k : Fin 5) : (A.transpose * symmetricNet r a b c) (top i) k =
        d i * symmetricNet r a b c (top i) k := by
      simp [Matrix.mul_apply, hcol i, ite_mul]
    rw [Matrix.mul_apply]
    simp_rw [h', net_row_top, mul_ite, mul_zero, ite_mul, zero_mul]
    simp
  have hTopZero (i : Fin 3) (j : Fin 5) (hij : j ≠ top i) : A (top i) j = 0 := by
    obtain ⟨a, b, c, h⟩ := hU 0 0 1
    have h' := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ => M (top i) j) h
    change (A.transpose * symmetricNet r 0 0 1 * A) (top i) j =
      symmetricNet r a b c (top i) j at h'
    rw [hrowConj, net_row_top, if_neg hij] at h'
    have hL : lineCoords r 0 0 1 i = 1 := by fin_cases i <;> simp [lineCoords]
    rw [hL] at h'
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (hd i) (by norm_num))
  have A03 : A 0 3 = 0 := hTopZero 0 3 (by decide)
  have A04 : A 0 4 = 0 := hTopZero 0 4 (by decide)
  have A13 : A 1 3 = 0 := hTopZero 1 3 (by decide)
  have A14 : A 1 4 = 0 := hTopZero 1 4 (by decide)
  have A23 : A 2 3 = 0 := hTopZero 2 3 (by decide)
  have A24 : A 2 4 = 0 := hTopZero 2 4 (by decide)
  let s : Fin 3 → ℂ := fun i => (d i)^2
  have heffects (a b c a' b' c' : ℂ)
      (h : A.transpose * symmetricNet r a b c * A = symmetricNet r a' b' c') :
      lineCoords r a' b' c' = s * lineCoords r a b c ∧
        symConic (lineCoords r a' b' c') =
          (lastBlock A).det^2 * symConic (lineCoords r a b c) := by
    constructor
    · funext i
      have h' := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℂ => M (top i) (top i)) h
      rw [hrowConj, hcol, net_row_top, if_pos rfl, if_pos rfl] at h'
      change lineCoords r a' b' c' i = (d i)^2 * lineCoords r a b c i
      linear_combination (1/6 : ℂ) * h'
    · have h' := congrArg lastBlock h
      have hblock : lastBlock (A.transpose * symmetricNet r a b c * A) =
          (lastBlock A).transpose * lastBlock (symmetricNet r a b c) * lastBlock A := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [lastBlock, bottom, Matrix.mul_apply, Fin.sum_univ_succ,
            A03, A04, A13, A14, A23, A24]
      rw [hblock] at h'
      have hdet := congrArg Matrix.det h'
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_lastBlock, det_lastBlock] at hdet
      rw [symConic_eq r a b c hr, symConic_eq r a' b' c' hr]
      linear_combination (9/4 : ℂ) * hdet
  have hs : ∀ v, symConic (s*v) = (lastBlock A).det^2 * symConic v := by
    intro v
    let x := decode r v 0
    let y := decode r v 1
    let z := decode r v 2
    have hv : lineCoords r x y z = v := decode_right r hr v
    obtain ⟨a', b', c', h⟩ := hU x y z
    obtain ⟨h1, h2⟩ := heffects x y z a' b' c' h
    rwa [hv, h1, hv] at h2
  obtain ⟨h01, h02⟩ := symConic_scale_eq (fun i => pow_ne_zero 2 (hd i)) hs
  have hs' (i : Fin 3) : s i = s 0 := by
    fin_cases i
    · rfl
    · exact h01.symm
    · exact h02.symm
  intro a b c
  obtain ⟨a', b', c', h⟩ := hU a b c
  change A.transpose * symmetricNet r a b c * A = (d 0)^2 • symmetricNet r a b c
  rw [h]
  have hL := (heffects a b c a' b' c' h).1
  have hL' : lineCoords r a' b' c' = lineCoords r (s 0*a) (s 0*b) (s 0*c) := by
    rw [hL]
    funext i
    change s i * lineCoords r a b c i = _
    rw [hs']
    fin_cases i <;> simp [lineCoords] <;> ring
  have hEq := congrArg (decode r) hL'
  rw [decode_left r a' b' c' hr, decode_left r _ _ _ hr] at hEq
  have ha := congrFun hEq (0 : Fin 3)
  have hb := congrFun hEq (1 : Fin 3)
  have hc := congrFun hEq (2 : Fin 3)
  change a' = s 0 * a at ha
  change b' = s 0 * b at hb
  change c' = s 0 * c at hc
  rw [ha, hb, hc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetricNet, s] <;> ring

end Paper60.Level63.UpperNet
