import WeightedComparison

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weighted

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH image_orb mem_orb_self)
open private modularLatticeScale modularLatticeScale_mul modularLatticeScale_ne_zero
  from CheckPaper60DiamondNormalization

open scoped ComplexConjugate

theorem affine_unique (z : ℍ) {a b c d : ℤ}
    (h : (a : ℂ) * z + b = c * z + d) : a = c ∧ b = d := by
  have hi := congrArg Complex.im h
  simp [Complex.mul_im] at hi
  have hac : a = c := hi.resolve_right z.im_pos.ne'
  subst c
  exact ⟨rfl, by exact_mod_cast add_left_cancel h⟩

theorem lattice_coords (z : ℍ) (x : ℂ) :
    x ∈ (pair z).lattice ↔ ∃ a b : ℤ, (a : ℂ) * z + b = x := by
  rw [pair, PeriodPair.ofTau_lattice, Submodule.span_insert]
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, h⟩ := Submodule.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨a, b, by simpa only [zsmul_eq_mul, mul_one] using h⟩
  · rintro ⟨a,b,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,
      _, Submodule.mem_span_singleton.mpr ⟨b,rfl⟩, by rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]⟩

private theorem orientation (z w : ℍ) (r : ℂ) (hr : r ≠ 0) {a b c d : ℤ}
    (h : (a : ℂ) * z + b = r * w) (h' : (c : ℂ) * z + d = r) :
    0 < a*d-b*c := by
  have he : ((a : ℂ) * z + b) * conj ((c : ℂ) * z + d) =
      (Complex.normSq r : ℂ) * w := by
    rw [h, h', mul_right_comm, Complex.mul_conj]
  have hi := congrArg Complex.im he
  simp [Complex.mul_im, Complex.mul_re] at hi
  have hh : ((a : ℝ) * d - b*c) * z.im = Complex.normSq r * w.im := by
    linear_combination hi
  have hp := pos_of_mul_pos_left (hh.symm ▸ mul_pos (Complex.normSq_pos.mpr hr) w.im_pos :
    0 < ((a : ℝ) * d - b*c) * z.im) z.im_pos.le
  exact_mod_cast hp

private theorem inverse_row (z w : ℍ) (r : ℂ) (hr : r ≠ 0)
    (hi : ∀ t, t ∈ (pair w).lattice ↔ r * t ∈ (pair z).lattice)
    {a b c d : ℤ} (h : (a : ℂ) * z + b = r * w) (h' : (c : ℂ) * z + d = r)
    (u v : ℤ) : ∃ m n : ℤ, m*a+n*c = u ∧ m*b+n*d = v := by
  let t := ((u : ℂ) * z + v) / r
  have ht : r * t = (u : ℂ) * z + v := mul_div_cancel₀ _ hr
  have hw : t ∈ (pair w).lattice := (hi _).mpr (by
    rw [ht, lattice_coords]; exact ⟨u,v,rfl⟩)
  obtain ⟨m,n,hm⟩ := (lattice_coords w _).mp hw
  refine ⟨m,n,affine_unique z ?_⟩
  push_cast
  rw [← ht, ← hm]
  linear_combination (m : ℂ)*h + (n : ℂ)*h'

/-- An isomorphism by a scalar between normalized lattices comes from SL₂(ℤ).
The sign of the determinant follows from the imaginary parts of the periods. -/
theorem lattice_matrix (z w : ℍ) (r : ℂ) (hr : r ≠ 0)
    (hi : ∀ t, t ∈ (pair w).lattice ↔ r * t ∈ (pair z).lattice) :
    ∃ γ : SL(2, ℤ), γ • z = w ∧ r = (γ 1 0 : ℂ) * z + γ 1 1 := by
  have hw : (w : ℂ) ∈ (pair w).lattice := by
    rw [pair, PeriodPair.ofTau_lattice]; exact Submodule.subset_span (by simp)
  have ho : (1 : ℂ) ∈ (pair w).lattice := by
    rw [pair, PeriodPair.ofTau_lattice]; exact Submodule.subset_span (by simp)
  obtain ⟨a,b,h⟩ := (lattice_coords z _).mp ((hi _).mp hw)
  obtain ⟨c,d,h'⟩ := (lattice_coords z _).mp ((hi _).mp ho)
  rw [mul_one] at h'
  obtain ⟨m,n,hm,hn⟩ := inverse_row z w r hr hi h h' 1 0
  obtain ⟨p,q,hp,hq⟩ := inverse_row z w r hr hi h h' 0 1
  have hdet : (a*d-b*c)*(m*q-n*p) = 1 := by
    calc
      _ = (m*a+n*c)*(p*b+q*d) - (m*b+n*d)*(p*a+q*c) := by ring
      _ = 1 := by rw [hm, hn, hp, hq]; norm_num
  have hd : a*d-b*c = 1 := by
    have hu : IsUnit (a*d-b*c) := ⟨⟨_, _, hdet, (mul_comm _ _).trans hdet⟩, rfl⟩
    have hpos := orientation z w r hr h h'
    rcases Int.isUnit_iff.mp hu with he|he <;> omega
  let γ : SL(2, ℤ) := ⟨!![a,b;c,d], by simpa [Matrix.det_fin_two] using hd⟩
  refine ⟨γ, ?_, h'.symm⟩
  apply UpperHalfPlane.ext
  have he := modularLatticeScale_mul γ z
  change ((c : ℂ)*z+d) * _ = (a : ℂ)*z+b at he
  rw [h',h] at he
  exact mul_left_cancel₀ hr he

end Paper60.Weighted
