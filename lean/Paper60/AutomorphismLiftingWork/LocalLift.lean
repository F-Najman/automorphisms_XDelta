import Paper60.AutomorphismLiftingWork.GermCover
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Local holomorphic lifts at elliptic points

Let `Γ ≤ PSL(2, ℝ)` be discrete and let `ψ` be a biholomorphism of the open quotient `Γ \ ℍ`
(here: a holomorphic map with a holomorphic left inverse) which preserves the orders of
stabilizers: if `ψ (Γ z) = Γ w` then `|Γ_z| = |Γ_w|`.  Then near every point of `ℍ` the map
`ψ ∘ π` has a holomorphic lift through the orbit projection `π`
(`exists_local_lift`).

At a point `z₀` with stabilizer of order `m`, the charts at `Γ z₀` and at `ψ (Γ z₀) = Γ σ` are
`τ ↦ discCoordinate z₀ τ ^ m` and `τ ↦ discCoordinate σ τ ^ m` (Tau Ceti's cyclic quotient model;
it is here that the order hypothesis is used).  In these charts `ψ` is a holomorphic function `h`
with `h 0 = 0` and `h' 0 ≠ 0`, and a lift is `τ ↦ σ_disc⁻¹ (r (discCoordinate z₀ τ))` for a
holomorphic `r` with `r w ^ m = h (w ^ m)`, which exists because `h s = s k(s)` with
`k(0) ≠ 0`, so that `r w = w · k(w ^ m) ^ (1 / m)` (`exists_root_comp_pow`). -/

noncomputable section

namespace Paper60.OrbifoldLiftWork

open MulAction UpperHalfPlane Filter Topology Set Subgroup.CompactifiedQuotient
open Paper60.FreeLiftWork
open scoped MatrixGroups Manifold ComplexConjugate ContDiff

/-! ### Holomorphic roots -/

/-- If `h` is holomorphic near `0` with `h 0 = 0` and `h' 0 ≠ 0`, then `w ↦ h (w ^ m)` has a
holomorphic `m`-th root vanishing at `0`. -/
theorem exists_root_comp_pow {m : ℕ} (hm : 0 < m) {h : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ h (Metric.ball 0 ρ)) (h0 : h 0 = 0) (h1 : deriv h 0 ≠ 0) :
    ∃ r : ℂ → ℂ, r 0 = 0 ∧ (∀ᶠ w in 𝓝 0, DifferentiableAt ℂ r w) ∧
      ∀ᶠ w in 𝓝 0, r w ^ m = h (w ^ m) := by
  have hball : Metric.ball (0 : ℂ) ρ ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hρ
  set k := dslope h 0 with hkdef
  have hk : DifferentiableOn ℂ k (Metric.ball 0 ρ) := (Complex.differentiableOn_dslope hball).mpr hd
  have hk0 : k 0 = deriv h 0 := dslope_same h 0
  have hk0' : k 0 ≠ 0 := hk0 ▸ h1
  have hhk : ∀ s, h s = s * k s := fun s ↦ by
    have := sub_smul_dslope h 0 s
    rw [sub_zero, smul_eq_mul, h0, sub_zero] at this
    exact this.symm
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (k 0) hm
  set ρf : ℂ → ℂ := fun s ↦ c * Complex.exp (Complex.log (k s / k 0) / m) with hρfdef
  have hkc : ContinuousAt k 0 := (hk.differentiableAt hball).continuousAt
  have hslit : ∀ᶠ s in 𝓝 0, k s / k 0 ∈ Complex.slitPlane ∧ DifferentiableAt ℂ k s := by
    have h1' : ContinuousAt (fun s ↦ k s / k 0) 0 := hkc.div_const _
    refine (h1'.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)).and ?_
    · change k 0 / k 0 ∈ Complex.slitPlane
      rw [div_self hk0']
      exact Complex.one_mem_slitPlane
    · filter_upwards [hball] with s hs
      exact hk.differentiableAt (Metric.isOpen_ball.mem_nhds hs)
  have hρd : ∀ᶠ s in 𝓝 0, DifferentiableAt ℂ ρf s := by
    filter_upwards [hslit] with s hs
    exact ((((hs.2.div_const _).clog hs.1).div_const _).cexp).const_mul _
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hρpow : ∀ᶠ s in 𝓝 0, ρf s ^ m = k s := by
    filter_upwards [hslit] with s hs
    have he : Complex.exp (Complex.log (k s / k 0) / m) ^ m = k s / k 0 := by
      rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ hmC,
        Complex.exp_log (Complex.slitPlane_ne_zero hs.1)]
    simp only [hρfdef, mul_pow, hc, he]
    field_simp
  have hpowc : Tendsto (fun w : ℂ ↦ w ^ m) (𝓝 0) (𝓝 0) := by
    have := (continuous_pow m).tendsto (0 : ℂ)
    rwa [zero_pow hm.ne'] at this
  refine ⟨fun w ↦ w * ρf (w ^ m), by simp, ?_, ?_⟩
  · filter_upwards [hpowc.eventually hρd] with w hw
    exact differentiableAt_id.mul (hw.comp w (differentiableAt_pow m))
  · filter_upwards [hpowc.eventually hρpow] with w hw
    rw [mul_pow, hw, hhk]

/-! ### Disc coordinates -/

/-- The inverse of the disc coordinate centred at `σ`, as a total function `ℂ → ℍ`. -/
def toHAt (σ : ℍ) (w : ℂ) : ℍ := ofComplex (((σ : ℂ) - conj (σ : ℂ) * w) / (1 - w))

theorem toHAt_eq (σ : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    toHAt σ w = (discCoordinateHomeomorph σ).symm (.mk w hw) := by
  rw [toHAt, ← ofComplex_apply ((discCoordinateHomeomorph σ).symm _),
    coe_discCoordinateHomeomorph_symm_apply, Complex.UnitDisc.coe_mk]

theorem mdifferentiableAt_toHAt (σ : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (toHAt σ) w := by
  have him : 0 < (((σ : ℂ) - conj (σ : ℂ) * w) / (1 - w)).im := by
    have h := ((discCoordinateHomeomorph σ).symm (.mk w hw)).im_pos
    rwa [← coe_im, coe_discCoordinateHomeomorph_symm_apply, Complex.UnitDisc.coe_mk] at h
  exact (mdifferentiableAt_ofComplex him).comp w
    (mdifferentiableAt_iff_differentiableAt.2 ((analyticOnNhd_discCoordinateHomeomorph_symm σ w
      (mem_ball_zero_iff.2 hw)).differentiableAt))

/-! ### Holomorphy on the open quotient -/

variable {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]

/-- A map into the open quotient is holomorphic as soon as its composite with the inclusion into
the compactified quotient is. -/
theorem mdifferentiableAt_of_ofQuotient_comp' {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {g : M → orbitRel.Quotient Γ ℍ} {x : M} (hc : ContinuousAt g x)
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ (ofQuotient (g τ) : Γ.CompactifiedQuotient)) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g x := by
  rw [mdifferentiableAt_iff_target] at h ⊢
  refine ⟨hc, ?_⟩
  have heq : (extChartAt 𝓘(ℂ) (ofQuotient (g x) : Γ.CompactifiedQuotient) ∘
      fun τ ↦ (ofQuotient (g τ) : Γ.CompactifiedQuotient)) = extChartAt 𝓘(ℂ) (g x) ∘ g := by
    funext τ
    simp only [Function.comp_apply, extChartAt, OpenPartialHomeomorph.extend_coe,
      chartAt_ofQuotient, ofQuotientChart_ofQuotient]
  rw [← heq]
  exact h.2

/-- A cusp-preserving automorphism of `X(Γ)` restricts to a holomorphic self-map of `Γ \ ℍ`. -/
theorem mdifferentiable_restrictQuot
    {u : Γ.CompactifiedQuotient ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Γ.CompactifiedQuotient}
    (hu : ∀ P, (∃ c, u P = ofCusp c) ↔ (∃ c, P = ofCusp c)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (restrictQuot u) := fun y ↦ by
  refine mdifferentiableAt_of_ofQuotient_comp' (continuous_restrictQuot hu).continuousAt ?_
  have heq : (fun y ↦ (ofQuotient (restrictQuot u y) : Γ.CompactifiedQuotient)) =
      u ∘ ofQuotient :=
    funext (ofQuotient_restrictQuot hu)
  rw [heq]
  exact ((u.mdifferentiable (by simp)).comp mdifferentiable_ofQuotient) y

/-! ### Local lifts -/

/-- The chart at an orbit is centred at that orbit. -/
theorem chartAt_self (q : orbitRel.Quotient Γ ℍ) : chartAt ℂ q q = 0 := by
  have h := Subgroup.stabilizerBallQuotientChart_mk (Subgroup.chartRadius_pos Γ q.out)
    (Subgroup.isOpenEmbedding_orbitRelQuotientMap_stabilizerBall_chartRadius Γ q.out)
    (τ := q.out) (by rw [dist_self]; exact Subgroup.chartRadius_pos Γ q.out)
  rw [Quotient.out_eq] at h
  rw [Subgroup.chartAt_eq, h, discCoordinate_self, zero_pow Nat.card_pos.ne']

/-- **Local lift at the chosen representative of an orbit.** -/
theorem exists_lift_near_out {ψ χ : orbitRel.Quotient Γ ℍ → orbitRel.Quotient Γ ℍ}
    (hψ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ) (hχ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) χ)
    (hχψ : ∀ y, χ (ψ y) = y)
    (hord : ∀ z w : ℍ, ψ (qmk Γ z) = qmk Γ w →
      Nat.card (stabilizer Γ z) = Nat.card (stabilizer Γ w))
    (q : orbitRel.Quotient Γ ℍ) :
    ∃ f : ℍ → ℍ, ∀ᶠ τ in 𝓝 q.out,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f τ ∧ qmk Γ (f τ) = ψ (qmk Γ τ) := by
  have hε := Subgroup.chartRadius_pos Γ q.out
  have hopen := Subgroup.isOpenEmbedding_orbitRelQuotientMap_stabilizerBall_chartRadius Γ q.out
  have hε' := Subgroup.chartRadius_pos Γ (ψ q).out
  have hopen' :=
    Subgroup.isOpenEmbedding_orbitRelQuotientMap_stabilizerBall_chartRadius Γ (ψ q).out
  have heq : chartAt ℂ q = Subgroup.stabilizerBallQuotientChart hε hopen :=
    Subgroup.chartAt_eq Γ q
  have heq' : chartAt ℂ (ψ q) = Subgroup.stabilizerBallQuotientChart hε' hopen' :=
    Subgroup.chartAt_eq Γ (ψ q)
  have hqq : qmk Γ q.out = q := Quotient.out_eq q
  have hqq' : qmk Γ (ψ q).out = ψ q := Quotient.out_eq (ψ q)
  have hmm : Nat.card (stabilizer Γ (ψ q).out) = Nat.card (stabilizer Γ q.out) :=
    (hord q.out (ψ q).out (by rw [hqq, hqq'])).symm
  set e := chartAt ℂ q with he
  set e' := chartAt ℂ (ψ q) with he'
  set m := Nat.card (stabilizer Γ q.out) with hmdef
  have hm : 0 < m := Nat.card_pos
  have he0 : e q = 0 := chartAt_self q
  have he0' : e' (ψ q) = 0 := chartAt_self (ψ q)
  have hqs : q ∈ e.source := mem_chart_source ℂ q
  have hqs' : ψ q ∈ e'.source := mem_chart_source ℂ (ψ q)
  have hes : e.symm 0 = q := by rw [← he0, e.left_inv hqs]
  have hes' : e'.symm 0 = ψ q := by rw [← he0', e'.left_inv hqs']
  -- The chart expression `h` of `ψ` and that of its left inverse.
  set T : Set ℂ := e.target ∩ e.symm ⁻¹' (ψ ⁻¹' e'.source) with hTdef
  have hTo : IsOpen T :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (e'.open_source.preimage hψ.continuous)
  have h0T : (0 : ℂ) ∈ T := by
    refine ⟨he0 ▸ e.map_source hqs, ?_⟩
    change ψ (e.symm 0) ∈ e'.source
    rw [hes]
    exact hqs'
  set h : ℂ → ℂ := fun s ↦ e' (ψ (e.symm s)) with hhdef
  set k : ℂ → ℂ := fun s ↦ e (χ (e'.symm s)) with hkdef
  have hdiff : ∀ s ∈ T, DifferentiableAt ℂ h s := by
    intro s hs
    have hx : e.symm s ∈ (chartAt ℂ q).source := e.map_target hs.1
    have h2 := ((mdifferentiableAt_iff_of_mem_source hx hs.2).mp (hψ (e.symm s))).2
    simp only [mfld_simps] at h2
    rw [e.right_inv hs.1] at h2
    exact differentiableWithinAt_univ.mp h2
  have hk0 : DifferentiableAt ℂ k 0 := by
    have hx : e'.symm 0 ∈ (chartAt ℂ (ψ q)).source := by rw [hes']; exact hqs'
    have hy : χ (e'.symm 0) ∈ (chartAt ℂ q).source := by rw [hes', hχψ]; exact hqs
    have h2 := ((mdifferentiableAt_iff_of_mem_source hx hy).mp (hχ (e'.symm 0))).2
    simp only [mfld_simps] at h2
    rw [e'.right_inv (he0' ▸ e'.map_source hqs')] at h2
    exact differentiableWithinAt_univ.mp h2
  have hh0 : h 0 = 0 := by
    change e' (ψ (e.symm 0)) = 0
    rw [hes, he0']
  have hkh : ∀ s ∈ T, k (h s) = s := by
    intro s hs
    change e (χ (e'.symm (e' (ψ (e.symm s))))) = s
    rw [e'.left_inv hs.2, hχψ, e.right_inv hs.1]
  have hderiv : deriv h 0 ≠ 0 := by
    have hk0' : DifferentiableAt ℂ k (h 0) := by rw [hh0]; exact hk0
    have h1 : HasDerivAt (k ∘ h) (deriv k (h 0) * deriv h 0) 0 :=
      hk0'.hasDerivAt.comp 0 (hdiff 0 h0T).hasDerivAt
    have h2 : HasDerivAt (k ∘ h) 1 0 := by
      refine (hasDerivAt_id 0).congr_of_eventuallyEq ?_
      filter_upwards [hTo.mem_nhds h0T] with s hs
      exact hkh s hs
    intro hcontra
    have := h1.unique h2
    rw [hcontra, mul_zero] at this
    exact zero_ne_one this
  -- The holomorphic root.
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hTo 0 h0T
  obtain ⟨r, hr0, hrd, hrpow⟩ := exists_root_comp_pow hm hρ
    (fun s hs ↦ (hdiff s (hball hs)).differentiableWithinAt) hh0 hderiv
  have hrc : ContinuousAt r 0 := hrd.self_of_nhds.continuousAt
  have htanh' : 0 < Real.tanh (Subgroup.chartRadius Γ (ψ q).out / 2) := by
    rw [← Real.tanh_zero]
    exact Real.tanh_strictMono (by linarith)
  have hrsmall : ∀ᶠ w in 𝓝 (0 : ℂ), ‖r w‖ < Real.tanh (Subgroup.chartRadius Γ (ψ q).out / 2) := by
    filter_upwards [hrc.eventually (Metric.ball_mem_nhds (r 0) htanh')] with w hw
    rwa [hr0, dist_zero_right] at hw
  have hdisc : Tendsto (discCoordinate q.out) (𝓝 q.out) (𝓝 0) := by
    have := (continuous_discCoordinate q.out).tendsto q.out
    rwa [discCoordinate_self] at this
  have hψc : ContinuousAt (fun τ ↦ ψ (qmk Γ τ)) q.out :=
    hψ.continuous.continuousAt.comp continuous_quotient_mk'.continuousAt
  have hsrc : ∀ᶠ τ in 𝓝 q.out, ψ (qmk Γ τ) ∈ e'.source := by
    refine hψc.eventually (e'.open_source.mem_nhds ?_)
    change ψ (qmk Γ q.out) ∈ e'.source
    rw [hqq]
    exact hqs'
  refine ⟨fun τ ↦ toHAt (ψ q).out (r (discCoordinate q.out τ)), ?_⟩
  filter_upwards [hdisc.eventually (hrd.and (hrpow.and hrsmall)), hsrc,
    Metric.ball_mem_nhds q.out hε] with τ hτ hτsrc hτball
  obtain ⟨hτd, hτpow, hτsmall⟩ := hτ
  set w := discCoordinate q.out τ with hwdef
  have hr1 : ‖r w‖ < 1 := hτsmall.trans (Real.tanh_lt_one _)
  have hA : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (r ∘ discCoordinate q.out) τ :=
    hτd.mdifferentiableAt.comp τ (mdifferentiable_discCoordinate q.out τ)
  have hB : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (toHAt (ψ q).out ∘ (r ∘ discCoordinate q.out)) τ :=
    MDifferentiableAt.comp (g := toHAt (ψ q).out) τ (mdifferentiableAt_toHAt (ψ q).out hr1) hA
  refine ⟨hB, ?_⟩
  have hτ1 : e (qmk Γ τ) = w ^ m := by
    rw [heq]
    exact Subgroup.stabilizerBallQuotientChart_mk hε hopen hτball
  have hτs : qmk Γ τ ∈ e.source := by
    rw [heq]
    exact (Subgroup.mem_stabilizerBallQuotientChart_source_iff hε hopen).2 ⟨1, by simpa using hτball⟩
  have hτ2 : e.symm (w ^ m) = qmk Γ τ := by rw [← hτ1, e.left_inv hτs]
  have hσ1 : qmk Γ (toHAt (ψ q).out (r w)) = e'.symm (r w ^ m) := by
    rw [toHAt_eq _ hr1, heq', ← hmm]
    exact (Subgroup.stabilizerBallQuotientChart_symm_pow hε' hopen' hτsmall).symm
  change qmk Γ (toHAt (ψ q).out (r w)) = ψ (qmk Γ τ)
  rw [hσ1, hτpow]
  change e'.symm (e' (ψ (e.symm (w ^ m)))) = ψ (qmk Γ τ)
  rw [hτ2, e'.left_inv hτsrc]

/-- **Local lifts exist everywhere.** -/
theorem exists_local_lift {ψ χ : orbitRel.Quotient Γ ℍ → orbitRel.Quotient Γ ℍ}
    (hψ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ψ) (hχ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) χ)
    (hχψ : ∀ y, χ (ψ y) = y)
    (hord : ∀ z w : ℍ, ψ (qmk Γ z) = qmk Γ w →
      Nat.card (stabilizer Γ z) = Nat.card (stabilizer Γ w))
    (z : ℍ) : ∃ (f : ℍ → ℍ) (V : Set ℍ), IsOpen V ∧ z ∈ V ∧
      IsLiftOn Γ (fun τ ↦ ψ (qmk Γ τ)) f V := by
  obtain ⟨f, hf⟩ := exists_lift_near_out hψ hχ hχψ hord (qmk Γ z)
  obtain ⟨g, hg⟩ : ∃ g : Γ, g • z = (qmk Γ z).out :=
    exists_smul_eq_of_qmk_eq (show qmk Γ (qmk Γ z).out = qmk Γ z from Quotient.out_eq _)
  have hc : ContinuousAt (fun τ : ℍ ↦ g • τ) z := (continuous_const_smul g).continuousAt
  have hf' : ∀ᶠ τ in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (g • τ) ∧
      qmk Γ (f (g • τ)) = ψ (qmk Γ (g • τ)) := hc.eventually (hg ▸ hf)
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.mp hf'
  refine ⟨fun τ ↦ f (g • τ), V, hVo, hzV, fun τ hτ ↦ ⟨?_, ?_⟩⟩
  · have hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ g • τ) τ := by
      simp only [Subgroup.smul_def]
      exact HalfPlaneAut.mdifferentiable_psl_smul (g : PSL(2, ℝ)) τ
    exact (hV τ hτ).1.comp τ hs
  · rw [(hV τ hτ).2, qmk_smul]

omit [DiscreteTopology Γ] in
/-- A map `ψ ∘ π` with `ψ` injective is not constant on any nonempty open set, as the orbits of
the countable group `Γ` are countable. -/
theorem exists_ne_of_injective [Countable Γ] {ψ : orbitRel.Quotient Γ ℍ → orbitRel.Quotient Γ ℍ}
    (hψ : Function.Injective ψ) (W : Set ℍ) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ w₁ ∈ W, ∃ w₂ ∈ W, ψ (qmk Γ w₁) ≠ ψ (qmk Γ w₂) := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨w₀, hw₀⟩ := hne
  have hsub : W ⊆ range (fun γ : Γ ↦ γ • w₀) := fun w hw ↦ by
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_qmk_eq (hψ (hcon w hw w₀ hw₀))
    exact ⟨γ, hγ⟩
  have hcount : ((↑) '' W : Set ℂ).Countable :=
    ((countable_range _).mono hsub).image _
  have hopen : IsOpen ((↑) '' W : Set ℂ) := isOpenEmbedding_coe.isOpenMap W hW
  obtain ⟨x, hx1, hx2⟩ :=
    (hcount.dense_compl ℝ).inter_open_nonempty _ hopen ⟨_, w₀, hw₀, rfl⟩
  exact hx2 hx1

end Paper60.OrbifoldLiftWork
