import Mathlib

/-! # Separating the two diamond eigenspaces by powers of Frobenius at 13 (level 48)

Linear algebra for the normality step of Table 1, row 23, under explicit hypotheses only. G, H and
δ are commuting endomorphisms of a vector space over a field of characteristic zero, with
- G² − HG + 13δ = 0, the Eichler–Shimura relation at 13 for G = ⟨13⟩F (here ⟨13⟩ = δ);
- δ² = 1;
- H = −2 on the δ = 1 eigenspace, and H³ + 16H = 0 on the δ = −1 eigenspace.

Write W = G².
* On δ = 1, W satisfies A(W) = W² + 22W + 169 = 0.
* On δ = −1, W satisfies B(W) = (W − 13)(W² − 10W + 169) = 0.
* No root t of A has t^k = 13^k (t/13 + 13/t = −22/13 is not an integer), and no root t of A has
  t^k = s^k for a root s of W² − 10W + 169: then z = t/s is a root of unity, and z + z⁻¹ would be
  an algebraic integer satisfying 169X² + 220X − 92 = 0, which reduces to a linear polynomial
  modulo 13 and has no integer root.
* Hence A is coprime to S_k(X^k), where S_k(Y) = (Y − 13^k)(Y² − v_k Y + 169^k) and v_k is the
  Lucas sequence of X² − 10X + 169. B divides S_k(X^k), so S_k(W^k) vanishes on δ = −1 and is
  invertible on δ = 1.

So any u commuting with a positive power of G commutes with δ
(`commute_delta_of_commute_frobenius_pow`). Neither finite-dimensionality nor diagonalizability is
assumed. The realization of G, H, δ on the Tate module at 13 is an input. -/

namespace Paper60.Row48Hecke.Normality

open Polynomial

/-! ### Number theory -/

/-- If t² + 22t + 169 = 0 then no positive power of t equals the same power of 13. -/
theorem not_pow_eq_thirteen_pow {L : Type*} [Field L] [CharZero L] {t : L} {n : ℕ}
    (hn : 0 < n) (ht : t ^ n = 13 ^ n) (hq : t ^ 2 + 22 * t + 169 = 0) : False := by
  have h13 : (13 : L) ≠ 0 := by exact_mod_cast (by norm_num : (13 : ℕ) ≠ 0)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at ht
    exact pow_ne_zero n h13 ht.symm
  set z := t / 13 with hzdef
  have hz : z ^ n = 1 := by rw [hzdef, div_pow, ht, div_self (pow_ne_zero _ h13)]
  have hz0 : z ≠ 0 := div_ne_zero ht0 h13
  have hint : IsIntegral ℤ z :=
    ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn.ne', by simp [hz]⟩
  have hinv : z⁻¹ = z ^ (n - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hz0, ← pow_succ, Nat.sub_add_cancel hn, hz]
  have hsum : IsIntegral ℤ (z + z⁻¹) := hint.add (hinv ▸ hint.pow _)
  have hval : z + z⁻¹ = algebraMap ℚ L (-22 / 13) := by
    rw [map_div₀, map_neg, map_ofNat, map_ofNat, hzdef, inv_div]
    field_simp
    linear_combination hq
  rw [hval] at hsum
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hsum)
  have hy' : (13 : ℚ) * y = -22 := by
    rw [algebraMap_int_eq, eq_intCast] at hy
    rw [hy]
    ring
  have hz' : (13 * y : ℤ) = -22 := by exact_mod_cast hy'
  omega

/-- No algebraic integer is a root of 169X² + 220X − 92. -/
theorem not_isIntegral_root {L : Type*} [Field L] [CharZero L] {s : L} (hs : IsIntegral ℤ s)
    (h : 169 * s ^ 2 + 220 * s - 92 = 0) : False := by
  let p : ℤ[X] := C 169 * X ^ 2 + C 220 * X - C 92
  have hp : aeval s p = 0 := by
    simpa [p, map_ofNat] using h
  have hdvd := minpoly.isIntegrallyClosed_dvd hs hp
  have hmon := minpoly.monic hs
  have hpos := minpoly.natDegree_pos hs
  let φ := Int.castRingHom (ZMod 13)
  have hdvd' := Polynomial.map_dvd φ hdvd
  have hpm : p.map φ = C 12 * X + C 12 := by
    simp only [p, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      map_C, map_X]
    have h1 : φ 169 = 0 := by decide
    have h2 : φ 220 = 12 := by decide
    have h3 : φ 92 = -12 := by decide
    rw [h1, h2, h3, C_0, zero_mul, zero_add, C_neg, sub_neg_eq_add]
  have hne : p.map φ ≠ 0 := by
    rw [hpm]
    intro h0
    have := congrArg (fun q : (ZMod 13)[X] ↦ q.coeff 0) h0
    simp at this
    exact absurd this (by decide)
  have hlin : (C (12 : ZMod 13) * X + C 12).natDegree = 1 := by
    rw [natDegree_add_C, natDegree_C_mul_X _ (by decide)]
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd' hne
  rw [hmon.natDegree_map, hpm] at hdeg
  rw [hlin] at hdeg
  have h1 : (minpoly ℤ s).natDegree = 1 := by omega
  have heq := hmon.eq_X_add_C h1
  have hroot := minpoly.aeval ℤ s
  rw [heq] at hroot
  simp only [map_add, aeval_X, eq_intCast, map_intCast] at hroot
  set c := (minpoly ℤ s).coeff 0
  have hs' : s = -(c : L) := by linear_combination hroot
  rw [hs'] at h
  have hz : ((169 * c ^ 2 - 220 * c - 92 : ℤ) : L) = 0 := by
    push_cast
    linear_combination h
  have hz' : 169 * c ^ 2 - 220 * c - 92 = 0 := by exact_mod_cast hz
  have hc1 : c ≤ 1 := by nlinarith
  have hc0 : 0 ≤ c := by nlinarith
  interval_cases c <;> omega

/-- A root of t² + 22t + 169 and a root of s² − 10s + 169 have no common positive power. -/
theorem not_pow_eq_pow {L : Type*} [Field L] [CharZero L] {a b : L} {k : ℕ} (hk : 0 < k)
    (ha : a ^ 2 + 22 * a + 169 = 0) (hb : b ^ 2 - 10 * b + 169 = 0) (h : a ^ k = b ^ k) :
    False := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    norm_num at hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    norm_num at ha
  set z := a / b with hzdef
  have hz : z ^ k = 1 := by rw [hzdef, div_pow, h, div_self (pow_ne_zero _ hb0)]
  have hz0 : z ≠ 0 := div_ne_zero ha0 hb0
  have hint : IsIntegral ℤ z :=
    ⟨X ^ k - C 1, monic_X_pow_sub_C 1 hk.ne', by simp [hz]⟩
  have hinv : z⁻¹ = z ^ (k - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hz0, ← pow_succ, Nat.sub_add_cancel hk, hz]
  have hsum : IsIntegral ℤ (z + z⁻¹) := hint.add (hinv ▸ hint.pow _)
  apply not_isIntegral_root hsum
  have hq : 169 * a ^ 4 + 220 * a ^ 3 * b + 246 * a ^ 2 * b ^ 2 + 220 * a * b ^ 3 +
      169 * b ^ 4 = 0 := by
    linear_combination (169 * a ^ 2 + 220 * a * b - 3718 * a + 246 * b ^ 2 - 4840 * b + 53235) * ha +
      (220 * a * b - 3212 * a + 169 * b ^ 2 + 1690 * b - 53235) * hb
  have hs : z + z⁻¹ = (a ^ 2 + b ^ 2) / (a * b) := by
    rw [hzdef, inv_div]
    field_simp
  rw [hs]
  field_simp
  linear_combination hq

/-! ### The Lucas sequence of X² − 10X + 169 -/

/-- vₙ = sⁿ + s'ⁿ for the two roots of X² − 10X + 169. -/
def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 10
  | n + 2 => 10 * lucas (n + 1) - 169 * lucas n

theorem lucas_eq {R : Type*} [CommRing R] (x y : R) (hs : x + y = 10) (hp : x * y = 169) :
    ∀ n, (lucas n : R) = x ^ n + y ^ n
  | 0 => by simp [lucas]; norm_num
  | 1 => by simp [lucas, hs]
  | n + 2 => by
    rw [lucas, Int.cast_sub, Int.cast_mul, Int.cast_mul, lucas_eq x y hs hp (n + 1),
      lucas_eq x y hs hp n]
    push_cast
    linear_combination (x ^ (n + 1) + y ^ (n + 1)) * hs.symm - (x ^ n + y ^ n) * hp.symm

theorem quad_dvd (K : Type*) [Field K] (n : ℕ) :
    (X ^ 2 - C 10 * X + C 169 : K[X]) ∣
      X ^ (2 * n) - C (lucas n : K) * X ^ n + C ((169 : K) ^ n) := by
  let f : K[X] := X ^ 2 - C 10 * X + C 169
  apply AdjoinRoot.mk_eq_zero.mp
  set x := AdjoinRoot.root f
  have hx : x ^ 2 - 10 * x + 169 = 0 := by
    have h := AdjoinRoot.mk_self (f := f)
    simpa [f, map_ofNat, x] using h
  have hl := lucas_eq x (10 - x) (by ring) (by linear_combination -hx) n
  simp only [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, map_intCast,
    map_ofNat]
  change x ^ (2 * n) - _ * x ^ n + _ = 0
  rw [hl, show (169 : AdjoinRoot f) = x * (10 - x) by linear_combination hx, mul_pow]
  ring

/-- S_k(Y) = (Y − 13^k)(Y² − v_k Y + 169^k). -/
noncomputable def S (K : Type*) [Field K] (n : ℕ) : K[X] :=
  (X - C ((13 : K) ^ n)) * (X ^ 2 - C (lucas n : K) * X + C ((169 : K) ^ n))

/-- B(X) = (X − 13)(X² − 10X + 169). -/
noncomputable def B (K : Type*) [Field K] : K[X] := (X - C 13) * (X ^ 2 - C 10 * X + C 169)

/-- A(X) = X² + 22X + 169. -/
noncomputable def A (K : Type*) [Field K] : K[X] := X ^ 2 + C 22 * X + C 169

theorem B_dvd (K : Type*) [Field K] (n : ℕ) : B K ∣ (S K n).comp (X ^ n) := by
  simp only [S, B, mul_comp, sub_comp, X_comp, C_comp, add_comp, mul_comp, pow_comp]
  apply mul_dvd_mul
  · rw [C_pow]
    exact sub_dvd_pow_sub_pow _ _ _
  · rw [← pow_mul, mul_comm n 2]
    simpa [pow_mul] using quad_dvd K n

theorem isCoprime_A_S (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    IsCoprime (A K) ((S K n).comp (X ^ n)) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun a ↦ ?_
  by_cases ha : aeval a (A K) = 0
  · right
    have ha' : a ^ 2 + 22 * a + 169 = 0 := by
      simpa [A, map_ofNat] using ha
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (X ^ 2 - C 10 * X + C 169 : L[X]) (by
      rw [show (X ^ 2 - C 10 * X + C 169 : L[X]).degree = 2 by compute_degree!]
      decide)
    have hb' : b ^ 2 - 10 * b + 169 = 0 := by simpa using hb
    have hl := lucas_eq b (10 - b) (by ring) (by linear_combination -hb') n
    simp only [S, aeval_comp, map_mul, map_sub, map_add, aeval_X,
      map_pow, map_intCast, map_ofNat]
    rw [hl]
    refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ not_pow_eq_thirteen_pow hn h ha') ?_
    have hfac : (a ^ n) ^ 2 - (b ^ n + (10 - b) ^ n) * a ^ n + (169 : L) ^ n =
        (a ^ n - b ^ n) * (a ^ n - (10 - b) ^ n) := by
      rw [show (169 : L) = b * (10 - b) by linear_combination hb', mul_pow]
      ring
    rw [hfac]
    refine mul_ne_zero (sub_ne_zero.mpr fun h ↦ not_pow_eq_pow hn ha' hb' h)
      (sub_ne_zero.mpr fun h ↦ not_pow_eq_pow hn ha' (by linear_combination hb') h)
  · left
    exact ha

/-! ### Operators -/

section Operators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Endomorphisms commuting with `x` commute with every polynomial in `x`. -/
theorem commute_aeval {u x : Module.End K V} (h : Commute u x) (p : K[X]) :
    Commute u (aeval x p) := by
  have hx : x ∈ Subalgebra.centralizer K ({u} : Set (Module.End K V)) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact h.eq
  have hmem : aeval x p ∈ Subalgebra.centralizer K ({u} : Set (Module.End K V)) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (Polynomial.aeval_mem_adjoin_singleton K x)
  rw [Subalgebra.mem_centralizer_iff] at hmem
  exact hmem u (Set.mem_singleton u)

theorem commute_aeval_aeval (x : Module.End K V) (p q : K[X]) :
    Commute (aeval x p) (aeval x q) := by
  change aeval x p * aeval x q = aeval x q * aeval x p
  rw [← map_mul, ← map_mul, mul_comm]

/-- **Separation.** If P vanishes on δ = −1 and has a left inverse β on δ = 1, every u commuting
with P commutes with δ. -/
theorem commute_of_separating (δ u P β : Module.End K V) (h2 : (2 : K) ≠ 0) (hδ : δ ^ 2 = 1)
    (hPδ : Commute P δ) (hβP : Commute β P)
    (hminus : ∀ x, δ x = -x → P x = 0) (hplus : ∀ x, δ x = x → β (P x) = x)
    (hu : Commute u P) : Commute u δ := by
  have hδδ (x : V) : δ (δ x) = x := by
    change (δ * δ) x = x
    rw [← sq, hδ]
    rfl
  have hβP' (x : V) : β (P x) = P (β x) := LinearMap.congr_fun hβP.eq x
  have hδP (x : V) : δ (P x) = P (δ x) := (LinearMap.congr_fun hPδ.eq x).symm
  have huP (x : V) : u (P x) = P (u x) := LinearMap.congr_fun hu.eq x
  have hdec (y : V) : y = (2 : K)⁻¹ • (y + δ y) + (2 : K)⁻¹ • (y - δ y) := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul K y, smul_smul, inv_mul_cancel₀ h2, one_smul]
  have hplus' (y : V) : δ ((2 : K)⁻¹ • (y + δ y)) = (2 : K)⁻¹ • (y + δ y) := by
    rw [map_smul, map_add, hδδ, add_comm]
  have hminus' (y : V) : δ ((2 : K)⁻¹ • (y - δ y)) = -((2 : K)⁻¹ • (y - δ y)) := by
    rw [map_smul, map_sub, hδδ, ← smul_neg, neg_sub]
  -- u preserves the minus space.
  have hA (x : V) (hx : δ x = -x) : δ (u x) = -(u x) := by
    have hPy : P (u x) = 0 := by rw [← huP, hminus x hx, map_zero]
    have hp : P ((2 : K)⁻¹ • (u x + δ (u x))) = 0 := by
      rw [map_smul, map_add, ← hδP, hPy, map_zero, add_zero, smul_zero]
    have h0 : (2 : K)⁻¹ • (u x + δ (u x)) = 0 := by
      rw [← hplus _ (hplus' (u x)), hp, map_zero]
    have h0' : u x + δ (u x) = 0 := (smul_eq_zero.mp h0).resolve_left (inv_ne_zero h2)
    exact eq_neg_of_add_eq_zero_right h0'
  -- u preserves the plus space.
  have hB' (x : V) (hx : δ x = x) : δ (u x) = u x := by
    have hx' : u x = P (u (β x)) := by
      rw [← huP, ← hβP', hplus x hx]
    set v := u (β x)
    have hv : P v = P ((2 : K)⁻¹ • (v + δ v)) := by
      conv_lhs => rw [hdec v]
      rw [map_add, hminus _ (hminus' v), add_zero]
    rw [hx', hv, hδP, hplus']
  apply LinearMap.ext
  intro x
  change u (δ x) = δ (u x)
  have hp : δ ((2 : K)⁻¹ • (x + δ x)) = (2 : K)⁻¹ • (x + δ x) := hplus' x
  have hm : δ ((2 : K)⁻¹ • (x - δ x)) = -((2 : K)⁻¹ • (x - δ x)) := hminus' x
  have e1 : δ x = (2 : K)⁻¹ • (x + δ x) + -((2 : K)⁻¹ • (x - δ x)) := by
    rw [← hp, ← hm, ← map_add, ← hdec x]
  have e2 : u x = u ((2 : K)⁻¹ • (x + δ x)) + u ((2 : K)⁻¹ • (x - δ x)) := by
    rw [← map_add, ← hdec x]
  rw [e1, map_add, map_neg, e2, map_add, hB' _ hp, hA _ hm]

/-- The double centralizer of {G, H, δ}; it is commutative when G, H and δ commute. -/
abbrev commAlg (G H E : Module.End K V) : Subalgebra K (Module.End K V) :=
  Subalgebra.centralizer K (Subalgebra.centralizer K ({G, H, E} : Set (Module.End K V)) :
    Set (Module.End K V))

theorem mem_commAlg {G H E a : Module.End K V} (ha : a ∈ ({G, H, E} : Set _)) :
    a ∈ commAlg G H E := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  exact ((Subalgebra.mem_centralizer_iff K).mp hg a ha).symm

private theorem gen_mem_centralizer {G H E : Module.End K V} (hGH : Commute G H)
    (hGE : Commute G E) (hHE : Commute H E) {a : Module.End K V} (ha : a ∈ ({G, H, E} : Set _)) :
    a ∈ Subalgebra.centralizer K ({G, H, E} : Set (Module.End K V)) := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hg
  rcases ha with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl
  all_goals first
    | rfl
    | exact hGH.eq | exact hGH.eq.symm | exact hGE.eq | exact hGE.eq.symm
    | exact hHE.eq | exact hHE.eq.symm

theorem commAlg_comm {G H E : Module.End K V} (hGH : Commute G H) (hGE : Commute G E)
    (hHE : Commute H E) {x y : Module.End K V} (hx : x ∈ commAlg G H E)
    (hy : y ∈ commAlg G H E) : x * y = y * x := by
  have hy' : y ∈ Subalgebra.centralizer K ({G, H, E} : Set (Module.End K V)) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    exact (Subalgebra.mem_centralizer_iff K).mp hy g (gen_mem_centralizer hGH hGE hHE hg)
  exact ((Subalgebra.mem_centralizer_iff K).mp hx y hy').symm

/-- The commutative ring structure on `commAlg G H E`. -/
@[instance_reducible]
def commAlgCommRing {G H E : Module.End K V} (hGH : Commute G H) (hGE : Commute G E)
    (hHE : Commute H E) : CommRing (commAlg G H E) :=
  { (commAlg G H E).toRing with
    mul_comm := fun x y ↦ Subtype.ext (commAlg_comm hGH hGE hHE x.2 y.2) }

end Operators

/-! ### The commutation criterion at 13 -/

/-- **Separation of the diamond eigenspaces at level 48.** An endomorphism commuting with some
positive power of G commutes with δ. -/
theorem commute_delta_of_commute_frobenius_pow {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (G H δ u : Module.End K V)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 13 * δ = 0) (hδ : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → (H + 2 : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → (H * (H ^ 2 + 16) : Module.End K V) x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u δ := by
  let _ : CommRing (commAlg G H δ) := commAlgCommRing hGH hGδ hHδ
  let g : commAlg G H δ := ⟨G, mem_commAlg (by simp)⟩
  let h : commAlg G H δ := ⟨H, mem_commAlg (by simp)⟩
  let d : commAlg G H δ := ⟨δ, mem_commAlg (by simp)⟩
  have R1 : g ^ 2 - h * g + 13 * d = 0 := Subtype.ext hq
  set W : Module.End K V := G ^ 2 with hW
  have hWδ : Commute W δ := hGδ.pow_left 2
  -- A(W) vanishes on δ = 1.
  have IA : (g ^ 2) ^ 2 + 22 * g ^ 2 + 169 =
      (g ^ 2 - 2 * g + 13) * g * (h + 2) + 13 * (g ^ 2 - 2 * g + 13) * (1 - d) := by
    linear_combination (g ^ 2 - 2 * g + 13) * R1
  have hAW : aeval W (A K) = W ^ 2 + 22 * W + 169 := by
    simp [A, map_ofNat]
  have hA (x : V) (hx : δ x = x) : aeval W (A K) x = 0 := by
    have e := congrArg (fun y : commAlg G H δ ↦ (y : Module.End K V) x) IA
    change ((G ^ 2) ^ 2 + 22 * G ^ 2 + 169 : Module.End K V) x =
      ((G ^ 2 - 2 * G + 13) * G * (H + 2) + 13 * (G ^ 2 - 2 * G + 13) * (1 - δ) :
        Module.End K V) x at e
    rw [hAW, e, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hplus x hx,
      map_zero, map_zero, zero_add, mul_apply_eq_comp, LinearMap.sub_apply,
      one_apply_eq_self, hx, sub_self, map_zero]
  -- B(W) vanishes on δ = −1.
  have IB : (g ^ 2 - 13) * ((g ^ 2) ^ 2 - 10 * g ^ 2 + 169) =
      g ^ 3 * (h * (h ^ 2 + 16)) -
        13 * ((g ^ 2 - 13) ^ 2 + (g ^ 2 - 13) * (g ^ 2 + 13 * d) + (g ^ 2 + 13 * d) ^ 2 +
          16 * g ^ 2) * (1 + d) := by
    linear_combination (g ^ 4 + g ^ 3 * h + g ^ 2 * h ^ 2 + 26 * g ^ 2 * d + 16 * g ^ 2 +
      13 * g * h * d + 169 * d ^ 2) * R1
  have hBW : aeval W (B K) = (W - 13) * (W ^ 2 - 10 * W + 169) := by
    simp [B, map_ofNat]
  have hB (x : V) (hx : δ x = -x) : aeval W (B K) x = 0 := by
    have e := congrArg (fun y : commAlg G H δ ↦ (y : Module.End K V) x) IB
    change ((G ^ 2 - 13) * ((G ^ 2) ^ 2 - 10 * G ^ 2 + 169) : Module.End K V) x =
      (G ^ 3 * (H * (H ^ 2 + 16)) -
        13 * ((G ^ 2 - 13) ^ 2 + (G ^ 2 - 13) * (G ^ 2 + 13 * δ) + (G ^ 2 + 13 * δ) ^ 2 +
          16 * G ^ 2) * (1 + δ) : Module.End K V) x at e
    rw [hBW, e, LinearMap.sub_apply, mul_apply_eq_comp, hminus x hx, map_zero,
      mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, hx, add_neg_cancel,
      map_zero, sub_zero]
  -- The separating polynomial.
  obtain ⟨α, β, hab⟩ := isCoprime_A_S K hk
  let P : Module.End K V := aeval W ((S K k).comp (X ^ k))
  have hPδ : Commute P δ := (commute_aeval hWδ.symm _).symm
  refine commute_of_separating δ u P (aeval W β) two_ne_zero hδ hPδ
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ := B_dvd K k
    change aeval W ((S K k).comp (X ^ k)) x = 0
    rw [hM, mul_comm, map_mul, mul_apply_eq_comp, hB x hx, map_zero]
  · intro x hx
    have e := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, hA x hx, map_zero, zero_add, one_apply_eq_self] at e
    exact e
  · have hP : P = aeval (W ^ k) (S K k) := by
      change aeval W ((S K k).comp (X ^ k)) = _
      rw [aeval_comp, aeval_X_pow]
    rw [hP]
    apply commute_aeval
    rw [hW, ← pow_mul, mul_comm, pow_mul]
    exact hu.pow_right 2

/-! ### Application to a Frobenius-equivariant faithful action -/

private theorem equivariant_power {K V Γ : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group Γ] (F : Module.End K V) (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ)
    (heq : ∀ g, F * ρ g = ρ (σ g) * F) (n : ℕ) (g : Γ) :
    F ^ n * ρ g = ρ (σ^[n] g) * F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, heq, mul_assoc, Function.iterate_succ_apply']

/-- **Centrality of the diamond in a Frobenius-equivariant faithful action.** For a finite group
acting faithfully with G ρ(g) = ρ(σ g) G, every element commutes with δ₀ whenever ρ(δ₀) = δ and
G, H, δ satisfy the hypotheses of `commute_delta_of_commute_frobenius_pow`. -/
theorem commute_of_frobenius_equivariant {K V Γ : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [Group Γ] [Finite Γ]
    (G H δ : Module.End K V) (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ) (δ₀ : Γ)
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGδ : Commute G δ) (hHδ : Commute H δ)
    (hq : G ^ 2 - H * G + 13 * δ = 0) (hδ2 : δ ^ 2 = 1)
    (hplus : ∀ x, δ x = x → (H + 2 : Module.End K V) x = 0)
    (hminus : ∀ x, δ x = -x → (H * (H ^ 2 + 16) : Module.End K V) x = 0)
    (hδ : ρ δ₀ = δ) (g : Γ) : Commute g δ₀ := by
  let e : Equiv.Perm Γ := σ.toEquiv
  have hm : 0 < orderOf e := orderOf_pos e
  have hper : σ^[orderOf e] g = g := by
    have hp := congrArg (fun t : Equiv.Perm Γ ↦ t g) (pow_orderOf_eq_one e)
    simp only [Equiv.Perm.coe_pow, Equiv.Perm.one_apply] at hp
    exact hp
  have hc : Commute (ρ g) (G ^ orderOf e) := by
    have h := equivariant_power G ρ σ heq (orderOf e) g
    rw [hper] at h
    exact h.symm
  have hcd := commute_delta_of_commute_frobenius_pow G H δ (ρ g) hGH hGδ hHδ hq hδ2 hplus hminus
    hm hc
  rw [← hδ] at hcd
  apply hfaith
  rw [map_mul, map_mul]
  exact hcd.eq

end Paper60.Row48Hecke.Normality

#print axioms Paper60.Row48Hecke.Normality.commute_delta_of_commute_frobenius_pow
#print axioms Paper60.Row48Hecke.Normality.commute_of_frobenius_equivariant
