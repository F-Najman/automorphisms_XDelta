import Mathlib

/-! # Separating the two diamond eigenspaces by powers of Frobenius at 7

Linear algebra for the remaining normality step at level 40, under explicit hypotheses only.
F, H and E are commuting endomorphisms of a vector space over a field of characteristic zero:
- F² − HF + 7E = 0, the Eichler–Shimura shape at 7;
- E⁴ = 1, so E⁻¹ = E³.

Put δ = E² and B = E⁻¹H² = E³H². Assume the stage-4 identities on the two eigenspaces of δ:
- on δ = 1, (B − 4)(B − 16) = 0;
- on δ = −1, H = 0.

* On δ = −1, F² = −7E, so F⁸ = 7⁴.
* On δ = 1, W = F²E⁻¹ satisfies (W² + 10W + 49)(W² − 2W + 49) = W²(B − 4)(B − 16) = 0. If z = W/7 were a
  root of unity, z + z⁻¹ ∈ {−10/7, 2/7} would be an algebraic integer, which is impossible. So the quartic is
  coprime to Xⁿ − 7ⁿ, and F^(8k) − 7^(4k) = W^(4k) − 7^(4k) is invertible on δ = 1.

Hence the kernel of F^(8k) − 7^(4k) is the δ = −1 eigenspace and its image contains the δ = 1 eigenspace. Any u
commuting with some positive power of F preserves both eigenspaces, so it commutes with δ
(`commute_delta_of_commute_frobenius_pow`). Neither finite-dimensionality nor algebraic closure is assumed.

The realization of F, H, E on a geometric representation, and the convention that E is the diamond at 7, are
inputs. -/

namespace Paper60.Row40Hecke.Normality

open Polynomial

/-! ### Roots of unity -/

/-- In characteristic zero, if t^n = 7^n with n > 0 and t² + ct + 49 = 0 for an integer c, then 7 ∣ c:
otherwise (t/7) + (t/7)⁻¹ = −c/7 would be a non-integral rational algebraic integer. -/
theorem seven_dvd_of_root {L : Type*} [Field L] [CharZero L] {c : ℤ} {t : L} {n : ℕ}
    (hn : 0 < n) (ht : t ^ n = 7 ^ n) (hq : t ^ 2 + c * t + 49 = 0) : (7 : ℤ) ∣ c := by
  have h7 : (7 : L) ≠ 0 := by exact_mod_cast (by norm_num : (7 : ℕ) ≠ 0)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at ht
    exact pow_ne_zero n h7 ht.symm
  set z := t / 7 with hzdef
  have hz : z ^ n = 1 := by rw [hzdef, div_pow, ht, div_self (pow_ne_zero _ h7)]
  have hz0 : z ≠ 0 := div_ne_zero ht0 h7
  have hint : IsIntegral ℤ z :=
    ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn.ne', by simp [hz]⟩
  have hinv : z⁻¹ = z ^ (n - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hz0, ← pow_succ, Nat.sub_add_cancel hn, hz]
  have hsum : IsIntegral ℤ (z + z⁻¹) := hint.add (hinv ▸ hint.pow _)
  have hval : z + z⁻¹ = algebraMap ℚ L (-(c : ℚ) / 7) := by
    rw [map_div₀, map_neg, map_intCast, map_ofNat, hzdef, inv_div]
    field_simp
    linear_combination hq
  rw [hval] at hsum
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp hsum)
  refine ⟨-y, ?_⟩
  have hy' : (7 : ℚ) * y = -c := by
    rw [algebraMap_int_eq, eq_intCast] at hy
    rw [hy]
    ring
  have hz' : (7 * y : ℤ) = -c := by exact_mod_cast hy'
  linarith

/-- The quartic satisfied by W = F²E⁻¹ on the δ = 1 eigenspace. -/
noncomputable def quartic (K : Type*) [Field K] : K[X] :=
  (X ^ 2 + 10 * X + 49) * (X ^ 2 - 2 * X + 49)

/-- The quartic has no root t with t^n = 7^n. -/
theorem isCoprime_quartic (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    IsCoprime (quartic K) (X ^ n - C ((7 : K) ^ n)) := by
  have : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K) _ _).mpr fun a ↦ ?_
  by_cases ha : a ^ n = 7 ^ n
  · left
    simp only [quartic, map_mul, map_add, map_sub, aeval_X_pow, aeval_X, map_ofNat]
    refine mul_ne_zero (fun h ↦ ?_) (fun h ↦ ?_)
    · have := seven_dvd_of_root (c := 10) hn ha (by push_cast; linear_combination h)
      omega
    · have := seven_dvd_of_root (c := -2) hn ha (by push_cast; linear_combination h)
      omega
  · right
    rw [map_sub, aeval_X_pow, aeval_C, map_pow, map_ofNat]
    exact sub_ne_zero.mpr ha

/-! ### A commutative algebra containing F, H and E -/

section Operators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The double centralizer of {F, H, E}; it is commutative when F, H and E commute. -/
abbrev commAlg (F H E : Module.End K V) : Subalgebra K (Module.End K V) :=
  Subalgebra.centralizer K (Subalgebra.centralizer K ({F, H, E} : Set (Module.End K V)) :
    Set (Module.End K V))

variable {F H E : Module.End K V} (hFH : Commute F H) (hFE : Commute F E) (hHE : Commute H E)
include hFH hFE hHE

private theorem gen_mem_centralizer {a : Module.End K V} (ha : a ∈ ({F, H, E} : Set _)) :
    a ∈ Subalgebra.centralizer K ({F, H, E} : Set (Module.End K V)) := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hg
  rcases ha with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl
  all_goals first
    | rfl
    | exact hFH.eq | exact hFH.eq.symm | exact hFE.eq | exact hFE.eq.symm
    | exact hHE.eq | exact hHE.eq.symm

omit hFH hFE hHE in
theorem mem_commAlg {a : Module.End K V} (ha : a ∈ ({F, H, E} : Set _)) : a ∈ commAlg F H E := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  have hg' := (Subalgebra.mem_centralizer_iff K).mp hg a ha
  exact hg'.symm

theorem commAlg_comm {x y : Module.End K V} (hx : x ∈ commAlg F H E) (hy : y ∈ commAlg F H E) :
    x * y = y * x := by
  have hy' : y ∈ Subalgebra.centralizer K ({F, H, E} : Set (Module.End K V)) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    exact (Subalgebra.mem_centralizer_iff K).mp hy g (gen_mem_centralizer hFH hFE hHE hg)
  exact ((Subalgebra.mem_centralizer_iff K).mp hx y hy').symm

/-- The commutative ring structure on `commAlg F H E`. -/
@[instance_reducible]
def commAlgCommRing : CommRing (commAlg F H E) :=
  { (commAlg F H E).toRing with
    mul_comm := fun x y ↦ Subtype.ext (commAlg_comm hFH hFE hHE x.2 y.2) }

end Operators

/-! ### The commutation criterion -/

/-- **Separation of the diamond eigenspaces.** An endomorphism commuting with some positive power
of F commutes with δ = E². Here B = E⁻¹H² is written E³H², since E⁴ = 1. -/
theorem commute_delta_of_commute_frobenius_pow {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (F H E u : Module.End K V)
    (hFH : Commute F H) (hFE : Commute F E) (hHE : Commute H E)
    (hq : F ^ 2 - H * F + 7 * E = 0) (hE : E ^ 4 = 1)
    (hplus : ∀ x, (E ^ 2) x = x →
      ((E ^ 3 * H ^ 2 - 4) * (E ^ 3 * H ^ 2 - 16) : Module.End K V) x = 0)
    (hminus : ∀ x, (E ^ 2) x = -x → H x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (F ^ k)) : Commute u (E ^ 2) := by
  let _ : CommRing (commAlg F H E) := commAlgCommRing hFH hFE hHE
  let f : commAlg F H E := ⟨F, mem_commAlg (by simp)⟩
  let h : commAlg F H E := ⟨H, mem_commAlg (by simp)⟩
  let e : commAlg F H E := ⟨E, mem_commAlg (by simp)⟩
  have R1 : f ^ 2 - h * f + 7 * e = 0 := Subtype.ext hq
  have R2 : e ^ 4 = 1 := Subtype.ext hE
  -- The quartic identity on the plus space, with integral coefficients computed by Sage `lift`.
  have IQ : ((f ^ 2 * e ^ 3) ^ 2 + 10 * (f ^ 2 * e ^ 3) + 49) *
      ((f ^ 2 * e ^ 3) ^ 2 - 2 * (f ^ 2 * e ^ 3) + 49) =
      (f ^ 2 * e ^ 3) ^ 2 * ((e ^ 3 * h ^ 2 - 4) * (e ^ 3 * h ^ 2 - 16)) := by
    linear_combination (f ^ 6 + f ^ 5 * h + f ^ 4 * h ^ 2 + f ^ 3 * h ^ 3 + f ^ 4 * e -
      6 * f ^ 3 * h * e + 7 * f ^ 2 * h ^ 2 * e + 7 * f ^ 2 * e ^ 2 + 49 * f * h * e ^ 2 +
      343 * e ^ 3) * R1 +
      (f ^ 8 * e ^ 8 - f ^ 4 * h ^ 4 * e ^ 8 + f ^ 8 * e ^ 4 - f ^ 4 * h ^ 4 * e ^ 4 +
      8 * f ^ 6 * e ^ 5 + 20 * f ^ 4 * h ^ 2 * e ^ 5 + f ^ 8 - f ^ 4 * h ^ 4 + 8 * f ^ 6 * e +
      20 * f ^ 4 * h ^ 2 * e + 14 * f ^ 4 * e ^ 2 - 2401) * R2
  -- F^(8k) = W^(4k) for W = F²E³.
  have IW : f ^ (8 * k) = (f ^ 2 * e ^ 3) ^ (4 * k) := by
    have h2 : f ^ 2 = (f ^ 2 * e ^ 3) * e := by linear_combination (-(f ^ 2)) * R2
    rw [show 8 * k = 2 * (4 * k) by ring, pow_mul, h2, mul_pow (f ^ 2 * e ^ 3) e, pow_mul e 4 k,
      R2, one_pow, mul_one, ← h2]
  -- On the minus space, F^8 − 7^4 factors through F H.
  have IM : f ^ 8 - 7 ^ 4 = ((f ^ 2 - 7 * e) * (f ^ 4 + 49 * e ^ 2)) * (f * h) := by
    linear_combination (7 : commAlg F H E) ^ 4 * R2 +
      ((f ^ 2 - 7 * e) * (f ^ 4 + 49 * e ^ 2)) * R1
  have IP : f ^ (8 * k) - 7 ^ (4 * k) =
      ((∑ i ∈ Finset.range k, (f ^ 8) ^ i * ((7 : commAlg F H E) ^ 4) ^ (k - 1 - i)) *
        ((f ^ 2 - 7 * e) * (f ^ 4 + 49 * e ^ 2))) * (f * h) := by
    rw [mul_assoc, ← IM, geom_sum₂_mul, ← pow_mul, ← pow_mul, mul_comm 8 k, mul_comm 4 k]
  -- Bézout on the plus space.
  obtain ⟨a, b, hab⟩ := isCoprime_quartic K (n := 4 * k) (by omega)
  have hB := congrArg (Polynomial.aeval (f ^ 2 * e ^ 3)) hab
  simp only [map_add, map_mul, map_one, quartic, map_sub, aeval_X, map_pow, map_ofNat] at hB
  rw [IQ, ← IW] at hB
  -- Transfer to endomorphisms.
  let P : Module.End K V := ((f ^ (8 * k) - 7 ^ (4 * k) : commAlg F H E) : Module.End K V)
  let β : Module.End K V := ((aeval (f ^ 2 * e ^ 3) b : commAlg F H E) : Module.End K V)
  let δ : Module.End K V := ((e ^ 2 : commAlg F H E) : Module.End K V)
  have hδE : δ = E ^ 2 := rfl
  have hcomm (x y : commAlg F H E) (v : V) :
      (x : Module.End K V) ((y : Module.End K V) v) = (y : Module.End K V) ((x : Module.End K V) v) :=
    LinearMap.congr_fun (commAlg_comm hFH hFE hHE x.2 y.2) v
  have hδδ (x : V) : δ (δ x) = x := by
    change (E ^ 2 * E ^ 2) x = x
    rw [← pow_add, hE]
    rfl
  have hPminus (x : V) (hx : δ x = -x) : P x = 0 := by
    change ((f ^ (8 * k) - 7 ^ (4 * k) : commAlg F H E) : Module.End K V) x = 0
    rw [IP]
    change ((((∑ i ∈ Finset.range k, (f ^ 8) ^ i * ((7 : commAlg F H E) ^ 4) ^ (k - 1 - i)) *
        ((f ^ 2 - 7 * e) * (f ^ 4 + 49 * e ^ 2))) : commAlg F H E) : Module.End K V) (F (H x)) = 0
    rw [hminus x hx, map_zero, map_zero]
  have hPplus (x : V) (hx : δ x = x) : β (P x) = x := by
    have h1 := congrArg (fun y : commAlg F H E ↦ (y : Module.End K V) x) hB
    change ((aeval (f ^ 2 * e ^ 3) a : commAlg F H E) : Module.End K V)
        (((F ^ 2 * E ^ 3) ^ 2 : Module.End K V)
          (((E ^ 3 * H ^ 2 - 4) * (E ^ 3 * H ^ 2 - 16) : Module.End K V) x)) +
      β (P x) = x at h1
    rwa [hplus x hx, map_zero, map_zero, zero_add] at h1
  have hβP (x : V) : β (P x) = P (β x) := hcomm _ _ x
  have hδP (x : V) : δ (P x) = P (δ x) := hcomm _ _ x
  have huP (x : V) : u (P x) = P (u x) := by
    have hc : Commute u P := by
      change Commute u (F ^ (8 * k) - 7 ^ (4 * k))
      refine Commute.sub_right ?_ ((Commute.ofNat_right u 7).pow_right _)
      rw [mul_comm, pow_mul]
      exact hu.pow_right 8
    exact LinearMap.congr_fun hc.eq x
  -- Decomposition into the two eigenspaces.
  have hdec (y : V) : y = (2 : K)⁻¹ • (y + δ y) + (2 : K)⁻¹ • (y - δ y) := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul K y, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  have hplus' (y : V) : δ ((2 : K)⁻¹ • (y + δ y)) = (2 : K)⁻¹ • (y + δ y) := by
    rw [map_smul, map_add, hδδ, add_comm]
  have hminus' (y : V) : δ ((2 : K)⁻¹ • (y - δ y)) = -((2 : K)⁻¹ • (y - δ y)) := by
    rw [map_smul, map_sub, hδδ, ← smul_neg, neg_sub]
  -- u preserves the minus space.
  have hA (x : V) (hx : δ x = -x) : δ (u x) = -(u x) := by
    have hPy : P (u x) = 0 := by rw [← huP, hPminus x hx, map_zero]
    have hp : P ((2 : K)⁻¹ • (u x + δ (u x))) = 0 := by
      rw [map_smul, map_add, ← hδP, hPy, map_zero, add_zero, smul_zero]
    have h0 : (2 : K)⁻¹ • (u x + δ (u x)) = 0 := by
      rw [← hPplus _ (hplus' (u x)), hp, map_zero]
    have h0' : u x + δ (u x) = 0 :=
      (smul_eq_zero.mp h0).resolve_left (inv_ne_zero two_ne_zero)
    exact eq_neg_of_add_eq_zero_right h0'
  -- u preserves the plus space.
  have hB' (x : V) (hx : δ x = x) : δ (u x) = u x := by
    have hx' : u x = P (u (β x)) := by
      rw [← huP, ← hβP, hPplus x hx]
    set v := u (β x)
    have hv : P v = P ((2 : K)⁻¹ • (v + δ v)) := by
      conv_lhs => rw [hdec v]
      rw [map_add, hPminus _ (hminus' v), add_zero]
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

/-! ### Application to a Frobenius-equivariant faithful action -/

private theorem equivariant_power {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group G] (F : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G)
    (heq : ∀ g, F * ρ g = ρ (σ g) * F) (n : ℕ) (g : G) :
    F ^ n * ρ g = ρ (σ^[n] g) * F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, heq, mul_assoc, Function.iterate_succ_apply']

/-- **Centrality of the diamond in a Frobenius-equivariant faithful action.** For a finite group
acting faithfully with F ρ(g) = ρ(σ g) F, every element commutes with δ₀ whenever ρ(δ₀) = E² and
F, H, E satisfy the hypotheses of `commute_delta_of_commute_frobenius_pow`. -/
theorem commute_of_frobenius_equivariant {K V G : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [Group G] [Finite G]
    (F H E : Module.End K V) (ρ : G →* Module.End K V) (σ : G ≃* G) (δ₀ : G)
    (hfaith : Function.Injective ρ) (heq : ∀ g, F * ρ g = ρ (σ g) * F)
    (hFH : Commute F H) (hFE : Commute F E) (hHE : Commute H E)
    (hq : F ^ 2 - H * F + 7 * E = 0) (hE : E ^ 4 = 1)
    (hplus : ∀ x, (E ^ 2) x = x →
      ((E ^ 3 * H ^ 2 - 4) * (E ^ 3 * H ^ 2 - 16) : Module.End K V) x = 0)
    (hminus : ∀ x, (E ^ 2) x = -x → H x = 0)
    (hδ : ρ δ₀ = E ^ 2) (g : G) : Commute g δ₀ := by
  let e : Equiv.Perm G := σ.toEquiv
  have hm : 0 < orderOf e := orderOf_pos e
  have hper : σ^[orderOf e] g = g := by
    have hp := congrArg (fun t : Equiv.Perm G ↦ t g) (pow_orderOf_eq_one e)
    simp only [Equiv.Perm.coe_pow, Equiv.Perm.one_apply] at hp
    exact hp
  have hc : Commute (ρ g) (F ^ orderOf e) := by
    have h := equivariant_power F ρ σ heq (orderOf e) g
    rw [hper] at h
    exact h.symm
  have hcd := commute_delta_of_commute_frobenius_pow F H E (ρ g) hFH hFE hHE hq hE hplus hminus
    hm hc
  rw [← hδ] at hcd
  apply hfaith
  rw [map_mul, map_mul]
  exact hcd.eq

end Paper60.Row40Hecke.Normality
