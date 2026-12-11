import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A quadratic relation and a nondegenerate similitude pairing determine the
Frobenius characteristic polynomial on an entire oldform block. -/

set_option autoImplicit false

namespace Paper60.OggPort

open Polynomial
open LinearMap

noncomputable section

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private theorem charpoly_of_shift_nilpotent (F : Module.End k V) (a : k)
    (h : IsNilpotent (F - a • 1)) : F.charpoly = (X - C a) ^ Module.finrank k V := by
  have he := h.charpoly_eq_X_pow_finrank
  rw [LinearMap.charpoly_sub_smul] at he
  have hh := congrArg (fun q : k[X] => q.comp (X - C a)) he
  simpa [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    Polynomial.pow_comp, sub_add_cancel] using hh

private theorem charpoly_scalar (a : k) :
    (a • (1 : Module.End k V)).charpoly = (X - C a) ^ Module.finrank k V := by
  apply charpoly_of_shift_nilpotent
  simp

private def eigenspaceDualMap (F : Module.End k V) (a b : k) (B : LinearMap.BilinForm k V) :
    F.eigenspace a →ₗ[k] Module.Dual k (F.eigenspace b) :=
  LinearMap.mk₂ k (fun x y => B x.val y.val)
    (fun x y z => LinearMap.congr_fun (B.map_add x.val y.val) z.val)
    (fun c x y => LinearMap.congr_fun (B.map_smul c x.val) y.val)
    (fun x y z => (B x.val).map_add y.val z.val)
    (fun c x y => (B x.val).map_smul c y.val)

omit [FiniteDimensional k V] in
private theorem eigenspace_isotropic (F : Module.End k V) (a μ : k) (B : LinearMap.BilinForm k V)
    (hB : ∀ x y, B (F x) (F y) = μ * B x y) (ha : a * a ≠ μ)
    (x y : F.eigenspace a) : B x.val y.val = 0 := by
  have hx := Module.End.mem_eigenspace_iff.mp x.property
  have hy := Module.End.mem_eigenspace_iff.mp y.property
  have h := hB x.val y.val
  simp only [hx, hy, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc] at h
  exact (mul_eq_zero.mp (show (a * a - μ) * B x.val y.val = 0 by
    rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr ha)

omit [FiniteDimensional k V] in
private theorem eigenspaceDualMap_injective (F : Module.End k V) (a b μ : k)
    (B : LinearMap.BilinForm k V) (hB : ∀ x y, B (F x) (F y) = μ * B x y)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) (ha : a * a ≠ μ)
    (hs : F.eigenspace a ⊔ F.eigenspace b = ⊤) :
    Function.Injective (eigenspaceDualMap F a b B) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply Subtype.ext
  apply hn
  intro z
  have hz : z ∈ F.eigenspace a ⊔ F.eigenspace b := hs.symm ▸ Submodule.mem_top
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (⟨w, hw⟩ : F.eigenspace b)
  change B x.val w = 0 at h
  rw [map_add, eigenspace_isotropic F a μ B hB ha x ⟨y, hy⟩, h, add_zero]

private theorem factor_quadratic [IsAlgClosed k] (t d : k) :
    ∃ a b : k, a + b = t ∧ a * b = d ∧
      (X ^ 2 - C t * X + C d : k[X]) = (X - C a) * (X - C b) := by
  let q : k[X] := X ^ 2 - C t * X + C d
  have hq : q.degree ≠ 0 := by
    intro h
    have hc : q.coeff 2 = 0 := coeff_eq_zero_of_degree_lt (by rw [h]; decide)
    simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_mul_X] at hc
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q hq
  let b := t - a
  have hab : a + b = t := by dsimp [b]; ring
  have hd : a * b = d := by
    change q.eval a = 0 at ha
    simp only [q, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at ha
    dsimp [b]
    linear_combination -ha
  refine ⟨a, b, hab, hd, ?_⟩
  rw [← hab, ← hd, map_add, map_mul]
  ring

/-- A nondegenerate pairing with multiplier equal to the constant term of an
annihilating quadratic forces the characteristic polynomial to be a power of
that quadratic. This includes the repeated-root case without semisimplicity. -/
theorem charpoly_eq_quadratic_pow_of_similitude [IsAlgClosed k]
    (F : Module.End k V) (B : LinearMap.BilinForm k V) (t d : k) (m : ℕ)
    (hd : d ≠ 0) (hdim : Module.finrank k V = 2 * m)
    (hB : ∀ x y, B (F x) (F y) = d * B x y)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hquad : aeval F (X ^ 2 - C t * X + C d : k[X]) = 0) :
    F.charpoly = (X ^ 2 - C t * X + C d) ^ m := by
  obtain ⟨a, b, _, hab, hq⟩ := factor_quadratic t d
  rw [hq] at hquad
  have hF : (F - a • 1) * (F - b • 1) = 0 := by
    simpa only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using hquad
  by_cases h : a = b
  · subst b
    have hnil : IsNilpotent (F - a • 1) := ⟨2, by rw [pow_two, hF]⟩
    rw [charpoly_of_shift_nilpotent F a hnil, hdim, hq, ← pow_two, ← pow_mul]
  have hrev : (F - b • 1) * (F - a • 1) = 0 := by
    rw [mul_comm] at hquad
    simpa only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using hquad
  let E := F.eigenspace a
  let W := F.eigenspace b
  have hs : E ⊔ W = ⊤ := by
    apply top_unique
    intro x _
    let y := (a - b)⁻¹ • (F x - b • x)
    let z := (a - b)⁻¹ • (a • x - F x)
    have hy : y ∈ E := by
      apply Module.End.mem_eigenspace_iff.mpr
      have hx := LinearMap.congr_fun hF x
      change F (F x - b • x) - a • (F x - b • x) = 0 at hx
      dsimp [y]
      rw [map_smul, sub_eq_zero.mp hx, smul_comm]
    have hz : z ∈ W := by
      apply Module.End.mem_eigenspace_iff.mpr
      have hx := LinearMap.congr_fun hrev x
      change F (F x - a • x) - b • (F x - a • x) = 0 at hx
      dsimp [z]
      have hflip : a • x - F x = -(F x - a • x) := (neg_sub _ _).symm
      rw [map_smul, hflip, map_neg, sub_eq_zero.mp hx]
      simp only [smul_neg]
      rw [smul_comm b (a - b)⁻¹]
    refine Submodule.mem_sup.mpr ⟨y, hy, z, hz, ?_⟩
    dsimp [y, z]
    rw [← smul_add, show F x - b • x + (a • x - F x) = (a - b) • x by
      rw [sub_smul]; abel, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h), one_smul]
  have ha : a ≠ 0 := fun h₀ => hd (by rw [← hab, h₀, zero_mul])
  have hb : b ≠ 0 := fun h₀ => hd (by rw [← hab, h₀, mul_zero])
  have hal : a * a ≠ d := fun hn => h (mul_left_cancel₀ ha (hn.trans hab.symm))
  have hbl : b * b ≠ d := fun he => h (mul_left_cancel₀ hb (he.trans (hab.symm.trans (mul_comm a b)))).symm
  have hdE : Module.finrank k E ≤ Module.finrank k W :=
    (LinearMap.finrank_le_finrank_of_injective (f := eigenspaceDualMap F a b B)
      (eigenspaceDualMap_injective F a b d B hB hn hal hs)).trans_eq Subspace.dual_finrank_eq
  have hdW : Module.finrank k W ≤ Module.finrank k E :=
    (LinearMap.finrank_le_finrank_of_injective (f := eigenspaceDualMap F b a B)
      (eigenspaceDualMap_injective F b a d B hB hn hbl (by rw [sup_comm]; exact hs))).trans_eq
        Subspace.dual_finrank_eq
  have hc : IsCompl E W := ⟨F.eigenspaces_iSupIndep.pairwiseDisjoint h, codisjoint_iff.mpr hs⟩
  let e := Submodule.prodEquivOfIsCompl E W hc
  have hdim' := e.finrank_eq
  rw [Module.finrank_prod, hdim] at hdim'
  have hmE : Module.finrank k E = m := by omega
  have hmW : Module.finrank k W = m := by omega
  let FF := (a • (1 : Module.End k E)).prodMap (b • (1 : Module.End k W))
  have hconj : e.symm.conj F = FF := by
    apply LinearMap.ext
    intro x
    apply e.injective
    change e (e.symm (F (e x))) = e (FF x)
    rw [e.apply_symm_apply]
    change F (Submodule.prodEquivOfIsCompl E W hc x) =
      Submodule.prodEquivOfIsCompl E W hc (FF x)
    simp only [Submodule.coe_prodEquivOfIsCompl', map_add]
    change F x.1.val + F x.2.val = a • x.1.val + b • x.2.val
    rw [Module.End.mem_eigenspace_iff.mp x.1.property, Module.End.mem_eigenspace_iff.mp x.2.property]
  rw [← e.symm.charpoly_conj F, hconj, LinearMap.charpoly_prodMap, charpoly_scalar, charpoly_scalar,
    hmE, hmW, ← mul_pow, hq]

/-- The multiplier of a nondegenerate alternating form in rank two is the
determinant, over the given coefficient field. -/
theorem det_eq_of_rankTwo_alternating_similitude
    (F : Module.End k V) (B : LinearMap.BilinForm k V) (d : k)
    (hdim : Module.finrank k V = 2) (ha : B.IsAlt) (hn : B.SeparatingLeft)
    (hB : ∀ x y, B (F x) (F y) = d * B x y) : F.det = d := by
  let b := Module.finBasisOfFinrankEq k V hdim
  have hexpand (x : V) : b.repr x 0 • b 0 + b.repr x 1 • b 1 = x := by
    simpa only [Fin.sum_univ_two] using b.sum_repr x
  have hform (x y : V) :
      B x y = (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) * B (b 0) (b 1) := by
    conv_lhs =>
      rw [← hexpand x, ← hexpand y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ha.self_eq_zero, ← ha.neg_eq (b 0) (b 1)]
    ring
  have hne : B (b 0) (b 1) ≠ 0 := by
    intro h
    apply b.ne_zero 0
    apply hn
    intro y
    rw [hform, h, mul_zero]
  have hdet : F.det =
      b.repr (F (b 0)) 0 * b.repr (F (b 1)) 1 -
        b.repr (F (b 0)) 1 * b.repr (F (b 1)) 0 := by
    rw [← LinearMap.det_toMatrix b F, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, mul_comm (b.repr (F (b 0)) 1)]
  apply mul_right_cancel₀ hne
  rw [← hB, hform (F (b 0)) (F (b 1)), hdet]

/-- The linear and constant coefficients of a specified rank-two polynomial
recover the trace and determinant of the endomorphism. -/
theorem trace_det_of_rankTwo_charpoly (F : Module.End k V) (t d : k)
    (hdim : Module.finrank k V = 2)
    (h : F.charpoly = X ^ 2 - C t * X + C d) :
    LinearMap.trace k V F = t ∧ F.det = d := by
  let b := Module.finBasisOfFinrankEq k V hdim
  have hc : (LinearMap.toMatrix b b F).charpoly = X ^ 2 - C t * X + C d := by
    rwa [LinearMap.charpoly_toMatrix]
  constructor
  · rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace_eq_neg_charpoly_coeff, hc, Fintype.card_fin]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_mul_X]
  · rw [← LinearMap.det_toMatrix b F, Matrix.det_eq_sign_charpoly_coeff, hc, Fintype.card_fin]
    simp [Polynomial.coeff_X_pow]

#print axioms trace_det_of_rankTwo_charpoly

#print axioms det_eq_of_rankTwo_alternating_similitude

#print axioms charpoly_eq_quadratic_pow_of_similitude

end
end Paper60.OggPort
