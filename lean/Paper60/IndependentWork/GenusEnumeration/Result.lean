import Paper60.Congruence
import Paper60.CompactCurve
import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.Genus
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
import TauCeti.Data.ZMod.Units

/-! # Genus of the signed intermediate curves `X_Δ(N)` and their enumeration

**Genus bridge.** For `-1 ∈ Δ ≤ (ℤ/N)ˣ` and `H = Γ_Δ(N)`:

* `index_gammaDelta`: `[SL₂(ℤ) : Γ_Δ(N)] = [SL₂(ℤ) : Γ₀(N)] · [(ℤ/N)ˣ : Δ]`;
* `card_orderTwoElliptic_gammaDelta`: `ε₂ = [(ℤ/N)ˣ : Δ] · #{u ∈ Δ | u² + 1 = 0}`;
* `card_orderThreeElliptic_gammaDelta`: `ε₃ = [(ℤ/N)ˣ : Δ] · #{u ∈ Δ | u² - u + 1 = 0}`;
* `card_cuspOrbit_gammaDelta`: `ε∞ = ∑_{g ∣ N} [(ℤ/(N/g))ˣ × (ℤ/g)ˣ : image of Δ]`;
* `twelve_mul_genus_gammaDelta`: the resulting genus formula for `Analytic.genus (gammaDelta N Δ)`.
-/

namespace Paper60.IndependentWork.GenusEnumeration

open Matrix Matrix.SpecialLinearGroup MulAction UpperHalfPlane ModularGroup CongruenceSubgroup
open TauCeti
open scoped MatrixGroups

/-! ### Index -/

/-- Coprime residues modulo `N` lift to the bottom row of a matrix in `SL₂(ℤ)`. -/
theorem exists_bottom_row {N : ℕ} {c d : ZMod N} (h : IsCoprime c d) :
    ∃ γ : SL(2, ℤ), ((γ 1 0 : ℤ) : ZMod N) = c ∧ ((γ 1 1 : ℤ) : ZMod N) = d := by
  obtain ⟨c₀, d₀, hc, hd, hcd⟩ := IsCoprime.exists_int_lifts h
  obtain ⟨γ, -, hγ⟩ := bottom_row_surj (show ![c₀, d₀] ∈
    {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from hcd)
  have hγc : γ 1 0 = c₀ := congrFun hγ 0
  have hγd : γ 1 1 = d₀ := congrFun hγ 1
  exact ⟨γ, by rw [hγc, hc], by rw [hγd, hd]⟩

theorem gamma0UnitMap_surjective (N : ℕ) : Function.Surjective (gamma0UnitMap N) := by
  intro v
  obtain ⟨γ, hc, hd⟩ := exists_bottom_row (N := N) (c := 0) (d := v) ⟨0, ↑v⁻¹, by simp⟩
  exact ⟨⟨γ, Gamma0_mem.mpr hc⟩, Units.ext (by rw [coe_gamma0UnitMap]; exact hd)⟩

/-- Every unit modulo `N` is the lower-right entry of an element of `Γ₀(N)`. -/
theorem exists_gamma0_of_unit {N : ℕ} (w : (ZMod N)ˣ) :
    ∃ δ : SL(2, ℤ), δ ∈ Gamma0 N ∧ ((δ 1 1 : ℤ) : ZMod N) = w := by
  obtain ⟨⟨δ, hδ⟩, h⟩ := gamma0UnitMap_surjective N w
  exact ⟨δ, hδ, by rw [← h, coe_gamma0UnitMap]⟩

theorem index_gammaDelta (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    (gammaDelta N Δ).index = (Gamma0 N).index * Δ.index := by
  rw [gammaDelta, Subgroup.index_map_subtype,
    Δ.index_comap_of_surjective (gamma0UnitMap_surjective N), mul_comm]

theorem withCenter_gammaDelta {N : ℕ} {Δ : Subgroup (ZMod N)ˣ} (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) :
    (gammaDelta N Δ).withCenter = gammaDelta N Δ :=
  Subgroup.withCenter_eq_self_iff.mpr
    (Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem.mpr ((neg_one_mem_gammaDelta_iff N Δ).mpr hneg))

/-! ### Elliptic points: a classification by invariants -/

/-- Orbits of stabilizer order `e` through `z₀`, classified by an invariant `R` that is unique,
left `H`-invariant, right invariant under the stabilizer of `z₀`, and complete. -/
noncomputable def ellipticEquivOfInvariant (H : Subgroup SL(2, ℤ)) (z₀ : ℍ) (e : ℕ) {X : Type*}
    (R : X → SL(2, ℤ) → Prop) (rep : X → SL(2, ℤ)) (hrep : ∀ x, R x (rep x))
    (huniq : ∀ x y γ, R x γ → R y γ → x = y)
    (hleft : ∀ x γ h, h ∈ H → R x γ → R x (h * γ))
    (hright : ∀ x γ s, R x γ → s • z₀ = z₀ → R x (γ * s))
    (hsame : ∀ x γ γ', R x γ → R x γ' → γ * γ'⁻¹ ∈ H)
    (hcard : ∀ γ : SL(2, ℤ),
      Nat.card (stabilizer (H.map sl2zToPSL2R) (γ • z₀)) = e ↔ ∃ x, R x γ)
    (horbit : ∀ z : ℍ, Nat.card (stabilizer (H.map sl2zToPSL2R) z) = e →
      ∃ γ : SL(2, ℤ), γ • z₀ = z) :
    X ≃ {q : orbitRel.Quotient (H.map sl2zToPSL2R) ℍ // cardStabilizerOnOrbit q = e} :=
  Equiv.ofBijective
    (fun x ↦ ⟨Quotient.mk'' (rep x • z₀), by
      rw [cardStabilizerOnOrbit_mk]
      exact (hcard _).mpr ⟨x, hrep x⟩⟩)
    ⟨fun x y hxy ↦ by
      obtain ⟨g, hg, hgz⟩ := (Subgroup.orbitRel_map_sl2zToPSL2R_iff _).mp
        (Quotient.exact' (congrArg Subtype.val hxy))
      set s := (rep x)⁻¹ * g * rep y
      have hs : s⁻¹ • z₀ = z₀ := by
        rw [inv_smul_eq_iff, mul_smul, mul_smul, hgz, inv_smul_smul]
      have hrep' : g * rep y * s⁻¹ = rep x := by
        simp only [s]
        group
      have h := hright y _ s⁻¹ (hleft y _ g hg (hrep y)) hs
      rw [hrep'] at h
      exact huniq x y (rep x) (hrep x) h,
    fun ⟨q, hq⟩ ↦ by
      induction q using Quotient.inductionOn' with
      | h z =>
        rw [cardStabilizerOnOrbit_mk] at hq
        obtain ⟨γ, rfl⟩ := horbit z hq
        obtain ⟨x, hγ⟩ := (hcard γ).mp hq
        exact ⟨x, Subtype.ext (Quotient.sound' ((Subgroup.orbitRel_map_sl2zToPSL2R_iff _).mpr
          ⟨rep x * γ⁻¹, hsame x _ _ (hrep x) hγ, by rw [mul_smul, inv_smul_smul]⟩))⟩⟩

section Delta

variable {N : ℕ} (Δ : Subgroup (ZMod N)ˣ)

/-- The invariant of a point `γ • z₀` of `X_Δ(N)`: the residue `x = c/d` (a unit of `Δ` that is a
root of `P`) and the class of `d` in `(ℤ/N)ˣ ⧸ Δ`. -/
def EllInv (P : ZMod N → Prop) (x : {u : Δ // P ((u : (ZMod N)ˣ) : ZMod N)} × ((ZMod N)ˣ ⧸ Δ))
    (γ : SL(2, ℤ)) : Prop :=
  ((γ 1 0 : ℤ) : ZMod N) = ((x.1.1 : (ZMod N)ˣ) : ZMod N) * (γ 1 1 : ℤ) ∧
    ∃ v : (ZMod N)ˣ, (v : ZMod N) = (γ 1 1 : ℤ) ∧ (v : (ZMod N)ˣ ⧸ Δ) = x.2

variable {Δ}

theorem ellInv_uniq {P : ZMod N → Prop} (x y) (γ : SL(2, ℤ)) (hx : EllInv Δ P x γ)
    (hy : EllInv Δ P y γ) : x = y := by
  obtain ⟨hcx, v, hv, hvx⟩ := hx
  obtain ⟨hcy, v', hv', hvy⟩ := hy
  have hvv : v = v' := Units.ext (hv.trans hv'.symm)
  subst hvv
  refine Prod.ext (Subtype.ext (Subtype.ext (Units.ext ?_))) (hvx.symm.trans hvy)
  have e : ((x.1.1 : (ZMod N)ˣ) : ZMod N) * v = ((y.1.1 : (ZMod N)ˣ) : ZMod N) * v := by
    rw [hv]; exact hcx.symm.trans hcy
  simpa using congrArg (· * ((v⁻¹ : (ZMod N)ˣ) : ZMod N)) e

theorem ellInv_left {P : ZMod N → Prop} (x) (γ h : SL(2, ℤ)) (hh : h ∈ gammaDelta N Δ)
    (hx : EllInv Δ P x γ) : EllInv Δ P x (h * γ) := by
  obtain ⟨h0, w, hw, hw1⟩ := mem_gammaDelta_entries_iff.mp hh
  obtain ⟨hc, v, hv, hvx⟩ := hx
  have e10 : (((h * γ) 1 0 : ℤ) : ZMod N) = (h 1 1 : ℤ) * (γ 1 0 : ℤ) := by
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, h0,
      zero_mul, zero_add]
  have e11 : (((h * γ) 1 1 : ℤ) : ZMod N) = (h 1 1 : ℤ) * (γ 1 1 : ℤ) := by
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, h0,
      zero_mul, zero_add]
  refine ⟨by rw [e10, e11, hc]; ring, w * v, by rw [e11, Units.val_mul, hw1, hv], ?_⟩
  rw [← hvx]
  refine QuotientGroup.eq.mpr ?_
  rw [_root_.mul_inv_rev, mul_assoc, mul_comm w⁻¹ v, ← mul_assoc, inv_mul_cancel, one_mul]
  exact Δ.inv_mem hw

theorem ellInv_same {P : ZMod N → Prop} (x) (γ γ' : SL(2, ℤ)) (hx : EllInv Δ P x γ)
    (hx' : EllInv Δ P x γ') : γ * γ'⁻¹ ∈ gammaDelta N Δ := by
  obtain ⟨hc, v, hv, hvx⟩ := hx
  obtain ⟨hc', v', hv', hvx'⟩ := hx'
  have hdet' := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N) γ'
  set X : ZMod N := ((x.1.1 : (ZMod N)ˣ) : ZMod N)
  set a' : ZMod N := ((γ' 0 0 : ℤ) : ZMod N)
  set b' : ZMod N := ((γ' 0 1 : ℤ) : ZMod N)
  set c' : ZMod N := ((γ' 1 0 : ℤ) : ZMod N)
  set d' : ZMod N := ((γ' 1 1 : ℤ) : ZMod N)
  set c : ZMod N := ((γ 1 0 : ℤ) : ZMod N)
  set d : ZMod N := ((γ 1 1 : ℤ) : ZMod N)
  have e1 : d' * (a' - b' * X) = 1 := by linear_combination hdet' + b' * hc'
  have hinv : (v' : ZMod N) * ((v'⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by simp
  have e2 : ((v'⁻¹ : (ZMod N)ˣ) : ZMod N) = a' - b' * X := by
    linear_combination (-((v'⁻¹ : (ZMod N)ˣ) : ZMod N)) * e1 + (a' - b' * X) * hinv
      - (a' - b' * X) * ((v'⁻¹ : (ZMod N)ˣ) : ZMod N) * hv'
  have hvv : v⁻¹ * v' ∈ Δ := QuotientGroup.eq.mp (hvx.trans hvx'.symm)
  refine mem_gammaDelta_entries_iff.mpr ⟨?_, v * v'⁻¹, ?_, ?_⟩
  · simp only [coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      Int.cast_add, Int.cast_mul, Int.cast_neg]
    change c * d' + d * -c' = 0
    rw [hc, hc']; ring
  · have := Δ.inv_mem hvv
    rwa [_root_.mul_inv_rev, inv_inv, mul_comm] at this
  · simp only [coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      Int.cast_add, Int.cast_mul, Int.cast_neg, Units.val_mul]
    change (v : ZMod N) * ((v'⁻¹ : (ZMod N)ˣ) : ZMod N) = c * -b' + d * a'
    rw [e2, hv, hc]; ring

theorem ellInv_rep_exists {P : ZMod N → Prop} (x) : ∃ γ : SL(2, ℤ), EllInv Δ P x γ := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective x.2
  obtain ⟨γ, hc, hd⟩ := exists_bottom_row (N := N)
    (c := ((x.1.1 : (ZMod N)ˣ) : ZMod N) * v) (d := v) ⟨0, ↑v⁻¹, by simp⟩
  exact ⟨γ, by rw [hc, hd], v, hd.symm, hv⟩

/-- Conjugates of stabilizer elements of `i` lie in `H` once `γ S γ⁻¹` does. -/
theorem conj_mem_of_smul_I {H : Subgroup SL(2, ℤ)} (hneg : (-1 : SL(2, ℤ)) ∈ H) {γ : SL(2, ℤ)}
    (hS : γ * S * γ⁻¹ ∈ H) {s : SL(2, ℤ)} (hs : s • I = I) : γ * s * γ⁻¹ ∈ H := by
  have hmem := stabilizer_I.mp hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · simpa using H.one_mem
  · simpa using hneg
  · exact hS
  · have : γ * -S * γ⁻¹ = -1 * (γ * S * γ⁻¹) := by simp
    rw [this]; exact H.mul_mem hneg hS

/-- Conjugates of stabilizer elements of `ρ` lie in `H` once `γ (T⁻¹ S) γ⁻¹` does. -/
theorem conj_mem_of_smul_ρ {H : Subgroup SL(2, ℤ)} (hneg : (-1 : SL(2, ℤ)) ∈ H) {γ : SL(2, ℤ)}
    (hS : γ * (T⁻¹ * S) * γ⁻¹ ∈ H) {s : SL(2, ℤ)} (hs : s • ρ = ρ) : γ * s * γ⁻¹ ∈ H := by
  have hmem := stabilizer_ρ.mp hs
  have hST : S * T = -1 * (T⁻¹ * S)⁻¹ := by
    have hS1 : (-1 : SL(2, ℤ)) * S⁻¹ = S := by rw [← S_mul_S_eq, mul_inv_cancel_right]
    rw [_root_.mul_inv_rev, inv_inv, ← mul_assoc, hS1]
  have hinv : γ * (T⁻¹ * S)⁻¹ * γ⁻¹ ∈ H := by
    have := H.inv_mem hS
    rwa [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← mul_assoc] at this
  have hST' : γ * (S * T) * γ⁻¹ ∈ H := by
    rw [hST, show γ * (-1 * (T⁻¹ * S)⁻¹) * γ⁻¹ = -1 * (γ * (T⁻¹ * S)⁻¹ * γ⁻¹) by simp]
    exact H.mul_mem hneg hinv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using H.one_mem
  · simpa using hneg
  · exact hST'
  · rw [show γ * -(S * T) * γ⁻¹ = -1 * (γ * (S * T) * γ⁻¹) by simp]
    exact H.mul_mem hneg hST'
  · exact hS
  · rw [show γ * -(T⁻¹ * S) * γ⁻¹ = -1 * (γ * (T⁻¹ * S) * γ⁻¹) by simp]
    exact H.mul_mem hneg hS

theorem conjS_apply_one_zero (γ : SL(2, ℤ)) :
    (γ * S * γ⁻¹) 1 0 = γ 1 0 ^ 2 + γ 1 1 ^ 2 := by
  simp only [coe_mul, coe_inv, adjugate_fin_two, coe_S, Matrix.mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  simp; ring

theorem conjS_apply_one_one (γ : SL(2, ℤ)) :
    (γ * S * γ⁻¹) 1 1 = -(γ 0 0 * γ 1 0 + γ 0 1 * γ 1 1) := by
  simp only [coe_mul, coe_inv, adjugate_fin_two, coe_S, Matrix.mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  simp; ring

theorem conjTS_apply_one_zero (γ : SL(2, ℤ)) :
    (γ * (T⁻¹ * S) * γ⁻¹) 1 0 = γ 1 0 ^ 2 - γ 1 0 * γ 1 1 + γ 1 1 ^ 2 := by
  simp only [coe_mul, coe_inv, adjugate_fin_two, coe_S, coe_T_inv, Matrix.mul_apply,
    Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  simp; ring

theorem conjTS_apply_one_one (γ : SL(2, ℤ)) :
    (γ * (T⁻¹ * S) * γ⁻¹) 1 1 = γ 0 1 * γ 1 0 - γ 0 1 * γ 1 1 - γ 0 0 * γ 1 0 := by
  simp only [coe_mul, coe_inv, adjugate_fin_two, coe_S, coe_T_inv, Matrix.mul_apply,
    Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  simp; ring

/-- `x ↦ x² + 1`, the polynomial of the elliptic points of order two. -/
def P2 (y : ZMod N) : Prop := y ^ 2 + 1 = 0
/-- `x ↦ x² - x + 1`, the polynomial of the elliptic points of order three. -/
def P3 (y : ZMod N) : Prop := y ^ 2 - y + 1 = 0

variable (hneg : (-1 : (ZMod N)ˣ) ∈ Δ)
include hneg

theorem card_stab_I_eq_two_iff (γ : SL(2, ℤ)) :
    Nat.card (stabilizer ((gammaDelta N Δ).map sl2zToPSL2R) (γ • I)) = 2 ↔
      ∃ x, EllInv Δ P2 x γ := by
  have key : Nat.card (stabilizer ((gammaDelta N Δ).map sl2zToPSL2R) (γ • I)) = 2 ↔
      γ * S * γ⁻¹ ∈ gammaDelta N Δ := by
    rw [Subgroup.card_stabilizer_map_smul_I]
    split_ifs with h <;> simp [h]
  rw [key, mem_gammaDelta_entries_iff, conjS_apply_one_zero, conjS_apply_one_one]
  push_cast
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N) γ
  unfold EllInv
  set a : ZMod N := ((γ 0 0 : ℤ) : ZMod N)
  set b : ZMod N := ((γ 0 1 : ℤ) : ZMod N)
  set c : ZMod N := ((γ 1 0 : ℤ) : ZMod N)
  set d : ZMod N := ((γ 1 1 : ℤ) : ZMod N)
  constructor
  · rintro ⟨h, u, hu, hu11⟩
    set u' := a - a * b * c - b ^ 2 * d
    have hud : d * u' = 1 := by linear_combination (1 - b * c) * hdet - b ^ 2 * h
    have hX : (c * u') ^ 2 + 1 = 0 := by linear_combination u' ^ 2 * h - (d * u' + 1) * hud
    have hc : c = c * u' * d := by linear_combination (-c) * hud
    have hval : (((-u : (ZMod N)ˣ)) : ZMod N) = c * u' := by
      rw [Units.val_neg, hu11]
      linear_combination (a + b * (c * u')) * hc + (c * u') * hdet + b * d * hX
    have hmem : -u ∈ Δ := by
      rw [← neg_one_mul]; exact Δ.mul_mem hneg hu
    let dU : (ZMod N)ˣ := ⟨d, u', hud, by rw [mul_comm]; exact hud⟩
    refine ⟨⟨⟨⟨-u, hmem⟩, show P2 _ by rw [P2, hval]; exact hX⟩, (dU : (ZMod N)ˣ ⧸ Δ)⟩,
      ?_, dU, rfl, rfl⟩
    change c = (((-u : (ZMod N)ˣ)) : ZMod N) * d
    rw [hval]; exact hc
  · rintro ⟨⟨⟨⟨X, hXΔ⟩, hX⟩, κ⟩, hc, -⟩
    change c = (X : ZMod N) * d at hc
    have hX' : (X : ZMod N) ^ 2 + 1 = 0 := hX
    refine ⟨by linear_combination (c + X * d) * hc + d ^ 2 * hX', -X, ?_, ?_⟩
    · rw [← neg_one_mul]; exact Δ.mul_mem hneg hXΔ
    · rw [Units.val_neg]
      linear_combination (a + b * X) * hc + (X : ZMod N) * hdet + b * d * hX'

theorem card_stab_ρ_eq_three_iff (γ : SL(2, ℤ)) :
    Nat.card (stabilizer ((gammaDelta N Δ).map sl2zToPSL2R) (γ • ρ)) = 3 ↔
      ∃ x, EllInv Δ P3 x γ := by
  have key : Nat.card (stabilizer ((gammaDelta N Δ).map sl2zToPSL2R) (γ • ρ)) = 3 ↔
      γ * (T⁻¹ * S) * γ⁻¹ ∈ gammaDelta N Δ := by
    rw [Subgroup.card_stabilizer_map_smul_ρ]
    split_ifs with h <;> simp [h]
  rw [key, mem_gammaDelta_entries_iff, conjTS_apply_one_zero, conjTS_apply_one_one]
  push_cast
  have hdet := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod N) γ
  unfold EllInv
  set a : ZMod N := ((γ 0 0 : ℤ) : ZMod N)
  set b : ZMod N := ((γ 0 1 : ℤ) : ZMod N)
  set c : ZMod N := ((γ 1 0 : ℤ) : ZMod N)
  set d : ZMod N := ((γ 1 1 : ℤ) : ZMod N)
  constructor
  · rintro ⟨h, u, hu, hu11⟩
    set u' := a - a * b * c + b ^ 2 * c - b ^ 2 * d
    have hud : d * u' = 1 := by linear_combination (1 - b * c) * hdet - b ^ 2 * h
    have hX : (c * u') ^ 2 - c * u' + 1 = 0 := by
      linear_combination u' ^ 2 * h + (c * u' - d * u' - 1) * hud
    have hc : c = c * u' * d := by linear_combination (-c) * hud
    have hval : (((-u : (ZMod N)ˣ)) : ZMod N) = c * u' := by
      rw [Units.val_neg, hu11]
      linear_combination (a + b * (c * u') - b) * hc + (c * u') * hdet + b * d * hX
    have hmem : -u ∈ Δ := by
      rw [← neg_one_mul]; exact Δ.mul_mem hneg hu
    let dU : (ZMod N)ˣ := ⟨d, u', hud, by rw [mul_comm]; exact hud⟩
    refine ⟨⟨⟨⟨-u, hmem⟩, show P3 _ by rw [P3, hval]; exact hX⟩, (dU : (ZMod N)ˣ ⧸ Δ)⟩,
      ?_, dU, rfl, rfl⟩
    change c = (((-u : (ZMod N)ˣ)) : ZMod N) * d
    rw [hval]; exact hc
  · rintro ⟨⟨⟨⟨X, hXΔ⟩, hX⟩, κ⟩, hc, -⟩
    change c = (X : ZMod N) * d at hc
    have hX' : (X : ZMod N) ^ 2 - X + 1 = 0 := hX
    refine ⟨by linear_combination (c + X * d - d) * hc + d ^ 2 * hX', -X, ?_, ?_⟩
    · rw [← neg_one_mul]; exact Δ.mul_mem hneg hXΔ
    · rw [Units.val_neg]
      linear_combination (a + b * X - b) * hc + (X : ZMod N) * hdet + b * d * hX'

/-- **Elliptic points of order two of `Γ_Δ(N)`** are classified by a root `u ∈ Δ` of `x² + 1`
and a class in `(ℤ/N)ˣ ⧸ Δ`. -/
noncomputable def orderTwoEllipticEquiv :
    {u : Δ // P2 ((u : (ZMod N)ˣ) : ZMod N)} × ((ZMod N)ˣ ⧸ Δ) ≃
      {q : orbitRel.Quotient ((gammaDelta N Δ).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 2} :=
  have hnegH : (-1 : SL(2, ℤ)) ∈ gammaDelta N Δ := (neg_one_mem_gammaDelta_iff N Δ).mpr hneg
  ellipticEquivOfInvariant (gammaDelta N Δ) I 2 (EllInv Δ P2)
    (fun x ↦ (ellInv_rep_exists x).choose) (fun x ↦ (ellInv_rep_exists x).choose_spec)
    ellInv_uniq ellInv_left
    (fun x γ s hx hs ↦ by
      have hS : γ * S * γ⁻¹ ∈ gammaDelta N Δ := by
        have := (card_stab_I_eq_two_iff hneg γ).mpr ⟨x, hx⟩
        rw [Subgroup.card_stabilizer_map_smul_I] at this
        split_ifs at this with h
        · exact h
        · omega
      have := ellInv_left x γ _ (conj_mem_of_smul_I hnegH hS hs) hx
      rwa [show γ * s * γ⁻¹ * γ = γ * s by group] at this)
    ellInv_same (card_stab_I_eq_two_iff hneg) fun z hz ↦ by
      rcases (gammaDelta N Δ).exists_smul_eq_of_card_stabilizer_ne_one (z := z) (by omega) with
        ⟨γ, hγ, -⟩ | ⟨γ, -, h3⟩
      exacts [⟨γ, hγ⟩, absurd (h3.symm.trans hz) (by decide)]

/-- **Elliptic points of order three of `Γ_Δ(N)`** are classified by a root `u ∈ Δ` of
`x² - x + 1` and a class in `(ℤ/N)ˣ ⧸ Δ`. -/
noncomputable def orderThreeEllipticEquiv :
    {u : Δ // P3 ((u : (ZMod N)ˣ) : ZMod N)} × ((ZMod N)ˣ ⧸ Δ) ≃
      {q : orbitRel.Quotient ((gammaDelta N Δ).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 3} :=
  have hnegH : (-1 : SL(2, ℤ)) ∈ gammaDelta N Δ := (neg_one_mem_gammaDelta_iff N Δ).mpr hneg
  ellipticEquivOfInvariant (gammaDelta N Δ) ρ 3 (EllInv Δ P3)
    (fun x ↦ (ellInv_rep_exists x).choose) (fun x ↦ (ellInv_rep_exists x).choose_spec)
    ellInv_uniq ellInv_left
    (fun x γ s hx hs ↦ by
      have hS : γ * (T⁻¹ * S) * γ⁻¹ ∈ gammaDelta N Δ := by
        have := (card_stab_ρ_eq_three_iff hneg γ).mpr ⟨x, hx⟩
        rw [Subgroup.card_stabilizer_map_smul_ρ] at this
        split_ifs at this with h
        · exact h
        · omega
      have := ellInv_left x γ _ (conj_mem_of_smul_ρ hnegH hS hs) hx
      rwa [show γ * s * γ⁻¹ * γ = γ * s by group] at this)
    ellInv_same (card_stab_ρ_eq_three_iff hneg) fun z hz ↦ by
      rcases (gammaDelta N Δ).exists_smul_eq_of_card_stabilizer_ne_one (z := z) (by omega) with
        ⟨γ, -, h2⟩ | ⟨γ, hγ, -⟩
      exacts [absurd (h2.symm.trans hz) (by decide), ⟨γ, hγ⟩]

/-- **`ε₂(Γ_Δ(N)) = [(ℤ/N)ˣ : Δ] · #{u ∈ Δ | u² + 1 = 0}`.** -/
theorem card_orderTwoElliptic_gammaDelta :
    Nat.card {q : orbitRel.Quotient ((gammaDelta N Δ).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 2} =
      Nat.card {u : Δ // P2 ((u : (ZMod N)ˣ) : ZMod N)} * Δ.index := by
  rw [← Nat.card_congr (orderTwoEllipticEquiv hneg), Nat.card_prod]; rfl

/-- **`ε₃(Γ_Δ(N)) = [(ℤ/N)ˣ : Δ] · #{u ∈ Δ | u² - u + 1 = 0}`.** -/
theorem card_orderThreeElliptic_gammaDelta :
    Nat.card {q : orbitRel.Quotient ((gammaDelta N Δ).map sl2zToPSL2R) ℍ //
      cardStabilizerOnOrbit q = 3} =
      Nat.card {u : Δ // P3 ((u : (ZMod N)ˣ) : ZMod N)} * Δ.index := by
  rw [← Nat.card_congr (orderThreeEllipticEquiv hneg), Nat.card_prod]; rfl

end Delta

/-! ### Cusps -/

section Cusps

variable {N : ℕ}

theorem divisor_dvd (g : N.divisors) : (g : ℕ) ∣ N := Nat.dvd_of_mem_divisors g.2
theorem codivisor_dvd (g : N.divisors) : N / (g : ℕ) ∣ N := Nat.div_dvd_of_dvd (divisor_dvd g)

/-- Reduction of a unit modulo `N / g` and modulo `g`. -/
def labelHom (g : N.divisors) : (ZMod N)ˣ →* (ZMod (N / g))ˣ × (ZMod g)ˣ :=
  (ZMod.unitsMap (codivisor_dvd g)).prod (ZMod.unitsMap (divisor_dvd g))

/-- Scaling of a `Γ₁(N)` cusp label `(g, c/g mod N/g, d mod g)` by a unit `w`. -/
def labelSMul (w : (ZMod N)ˣ) (ℓ : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
    Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ :=
  ⟨ℓ.1, labelHom ℓ.1 w * ℓ.2⟩

theorem labelSMul_mul (w w' : (ZMod N)ˣ) (ℓ) :
    labelSMul (w * w') ℓ = labelSMul w (labelSMul w' ℓ) :=
  Sigma.ext rfl (heq_of_eq (by dsimp only [labelSMul]; rw [map_mul, mul_assoc]))

theorem labelSMul_one (ℓ : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
    labelSMul 1 ℓ = ℓ :=
  Sigma.ext rfl (heq_of_eq (by dsimp only [labelSMul]; rw [map_one, one_mul]))

variable [NeZero N]

/-- **The label of `δ γ` for `δ ∈ Γ₀(N)`** is the label of `γ` scaled by the lower-right entry
of `δ`. -/
theorem gamma1CuspLabel_mul_of_mem_Gamma0 {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma0 N) {w : (ZMod N)ˣ}
    (hw : (w : ZMod N) = ((δ 1 1 : ℤ) : ZMod N)) (γ : SL(2, ℤ)) :
    gamma1CuspLabel N (δ * γ) = labelSMul w (gamma1CuspLabel N γ) := by
  have hl1 := coe_gamma1CuspLabel_fst (N := N) γ
  have hl2 := coe_gamma1CuspLabel_snd_fst (N := N) γ
  have hl3 := coe_gamma1CuspLabel_snd_snd (N := N) γ
  rcases hlab : gamma1CuspLabel N γ with ⟨⟨g, hg⟩, p₁, p₂⟩
  rw [hlab] at hl1 hl2 hl3
  change g = Int.gcd (γ 1 0) N at hl1
  change (p₁ : ZMod (N / g)) = ((γ 1 0 / Int.gcd (γ 1 0) N : ℤ) : ZMod (N / g)) at hl2
  change (p₂ : ZMod g) = ((γ 1 1 : ℤ) : ZMod g) at hl3
  rw [← hl1] at hl2
  have hgc : (g : ℤ) ∣ γ 1 0 := hl1 ▸ Int.gcd_dvd_left ..
  obtain ⟨k, hk⟩ : (N : ℤ) ∣ δ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδ)
  obtain ⟨c₁, hc₁⟩ := hgc
  have hgpos : 0 < g := Nat.pos_of_mem_divisors hg
  have hNg : (N : ℤ) = g * ((N / g : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)).symm
  have e10 : (δ * γ) 1 0 = δ 1 1 * γ 1 0 + (k * γ 0 0) * N := by
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hk]; ring
  have e11 : (δ * γ) 1 1 = δ 1 1 * γ 1 1 + (k * γ 0 1) * N := by
    simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hk]; ring
  -- `δ₁₁` is coprime to `N`
  have hcop : IsCoprime (δ 1 1) (N : ℤ) := by
    have hdet := δ.det_coe
    rw [det_fin_two, hk] at hdet
    exact ⟨δ 0 0, -(δ 0 1 * k), by linear_combination hdet⟩
  have hcopN : Nat.Coprime (δ 1 1).natAbs N := by
    have := Int.isCoprime_iff_gcd_eq_one.mp hcop
    rwa [Int.gcd_eq_natAbs, Int.natAbs_natCast] at this
  have h₁ : Int.gcd ((δ * γ) 1 0) N = g := by
    rw [e10, Int.gcd_add_mul_right_left, Int.gcd_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast,
      Nat.Coprime.gcd_mul_left_cancel _ hcopN, hl1, Int.gcd_eq_natAbs, Int.natAbs_natCast]
  have hw' (m : ℕ) (hm : m ∣ N) : ((ZMod.unitsMap hm w : (ZMod m)ˣ) : ZMod m) =
      ((δ 1 1 : ℤ) : ZMod m) := by
    rw [ZMod.unitsMap_val, hw, ZMod.cast_intCast hm]
  refine gamma1CuspLabel_eq_mk (N := N) (γ := δ * γ) hg
    (u := (labelHom ⟨g, hg⟩ w * (p₁, p₂)).1)
    (v := (labelHom ⟨g, hg⟩ w * (p₁, p₂)).2) h₁ ?_ ?_
  · simp only [labelHom, Prod.fst_mul, MonoidHom.prod_apply, Units.val_mul]
    rw [hw' _ (codivisor_dvd ⟨g, hg⟩), hl2, e10, hc₁, hNg]
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
    rw [show δ 1 1 * (↑g * c₁) + k * γ 0 0 * (↑g * ↑(N / g)) =
      ↑g * (δ 1 1 * c₁ + k * γ 0 0 * ↑(N / g)) by ring,
      Int.mul_ediv_cancel_left _ hg0, Int.mul_ediv_cancel_left _ hg0]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero]
  · simp only [labelHom, Prod.snd_mul, MonoidHom.prod_apply, Units.val_mul]
    rw [hw' _ (divisor_dvd ⟨g, hg⟩), hl3, e11, hNg]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      zero_mul, add_zero]

theorem labelHom_neg_one (g : N.divisors) : labelHom g (-1) = -1 := by
  ext <;> simp [labelHom, ZMod.unitsMap]

variable {Δ : Subgroup (ZMod N)ˣ}

/-- **Equivalence of cusps of `Γ_Δ(N)`**: `γ • ∞ ~ γ' • ∞` exactly when the `Γ₁(N)`-label of `γ'`
is that of `γ` scaled by an element of `Δ`. -/
theorem cuspOrbitOfSL2Z_gammaDelta_eq_iff (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) (γ γ' : SL(2, ℤ)) :
    (gammaDelta N Δ).cuspOrbitOfSL2Z γ = (gammaDelta N Δ).cuspOrbitOfSL2Z γ' ↔
      ∃ w ∈ Δ, gamma1CuspLabel N γ' = labelSMul w (gamma1CuspLabel N γ) := by
  constructor
  · rw [Subgroup.cuspOrbitOfSL2Z_eq_iff]
    rintro ⟨h, hh, hM⟩
    obtain ⟨hh0, w₀, hw₀, hw₀'⟩ := mem_gammaDelta_iff.mp hh
    obtain ⟨M, hMdef⟩ : ∃ M, γ⁻¹ * h * γ' = M := ⟨_, rfl⟩
    have hhM : h * γ' = γ * M := by rw [← hMdef]; group
    rw [hMdef] at hM
    have hL := gamma1CuspLabel_mul_of_mem_Gamma0 hh0 hw₀' γ'
    rw [hhM] at hL
    have hdet := M.det_coe
    rw [det_fin_two, hM, mul_zero, sub_zero] at hdet
    -- the label of `γ M` is `± label γ`
    obtain ⟨ε, hε, hεL⟩ : ∃ ε ∈ Δ, gamma1CuspLabel N (γ * M) =
        labelSMul ε (gamma1CuspLabel N γ) := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨hm0, hm1⟩ | ⟨hm0, hm1⟩
      · refine ⟨1, Δ.one_mem, ?_⟩
        rw [labelSMul_one, gamma1CuspLabel_eq_iff]
        refine ⟨?_, -M 0 1, ?_⟩ <;>
          simp only [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hm0, hm1, hM] <;> push_cast <;>
          ring
      · refine ⟨-1, hneg, ?_⟩
        have hneg' : gamma1CuspLabel N (-γ) = labelSMul (-1) (gamma1CuspLabel N γ) := by
          rw [gamma1CuspLabel_neg]
          refine Sigma.ext rfl (heq_of_eq ?_)
          simp only [labelSMul, labelHom_neg_one]
          exact Prod.ext (by simp) (by simp)
        rw [← hneg', gamma1CuspLabel_eq_iff]
        refine ⟨?_, M 0 1, ?_⟩ <;>
          simp only [coe_mul, coe_neg, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, hm0,
            hm1, hM] <;> push_cast <;> ring
    refine ⟨w₀⁻¹ * ε, Δ.mul_mem (Δ.inv_mem hw₀) hε, ?_⟩
    rw [labelSMul_mul, ← hεL, hL, ← labelSMul_mul, inv_mul_cancel, labelSMul_one]
  · rintro ⟨w, hw, hl⟩
    obtain ⟨δ, hδ, hδw⟩ := exists_gamma0_of_unit w
    have hδΔ : δ ∈ gammaDelta N Δ := mem_gammaDelta_iff.mpr ⟨hδ, w, hw, hδw.symm⟩
    have h1 : (Gamma1 N).cuspOrbitOfSL2Z (δ * γ) = (Gamma1 N).cuspOrbitOfSL2Z γ' :=
      (cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel _ _).mpr
        (Or.inl ((gamma1CuspLabel_mul_of_mem_Gamma0 hδ hδw.symm γ).trans hl.symm))
    rw [Subgroup.cuspOrbitOfSL2Z_eq_iff] at h1
    obtain ⟨h, hh, he⟩ := h1
    have e1 : (gammaDelta N Δ).cuspOrbitOfSL2Z γ = (gammaDelta N Δ).cuspOrbitOfSL2Z (δ * γ) :=
      (Subgroup.cuspOrbitOfSL2Z_eq_iff _ _ _).mpr
        ⟨δ⁻¹, (gammaDelta N Δ).inv_mem hδΔ, by simp⟩
    rw [e1]
    exact (Subgroup.cuspOrbitOfSL2Z_eq_iff _ _ _).mpr ⟨h, gamma1_le_gammaDelta N Δ hh, he⟩

variable (Δ) in
/-- The key of a label: its divisor and the class of its units modulo the image of `Δ`. -/
def cuspKey (ℓ : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
    Σ g : N.divisors, ((ZMod (N / g))ˣ × (ZMod g)ˣ) ⧸ (Δ.map (labelHom g)) :=
  ⟨ℓ.1, QuotientGroup.mk ℓ.2⟩

theorem cuspKey_eq_iff (ℓ ℓ' : Σ g : N.divisors, (ZMod (N / g))ˣ × (ZMod g)ˣ) :
    cuspKey Δ ℓ = cuspKey Δ ℓ' ↔ ∃ w ∈ Δ, ℓ' = labelSMul w ℓ := by
  obtain ⟨g, p⟩ := ℓ
  obtain ⟨g', p'⟩ := ℓ'
  simp only [cuspKey, labelSMul, Sigma.mk.inj_iff]
  constructor
  · rintro ⟨rfl, h⟩
    obtain ⟨w, hw, hw'⟩ := Subgroup.mem_map.mp (QuotientGroup.eq.mp (eq_of_heq h))
    refine ⟨w, hw, rfl, heq_of_eq ?_⟩
    rw [hw', mul_comm p⁻¹ p', mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨w, hw, rfl, h⟩
    refine ⟨rfl, heq_of_eq (QuotientGroup.eq.mpr ⟨w, hw, ?_⟩)⟩
    rw [eq_of_heq h, mul_comm (labelHom _ w) p, ← mul_assoc, inv_mul_cancel, one_mul]

/-- **`ε∞(Γ_Δ(N)) = ∑_{g ∣ N} [(ℤ/(N/g))ˣ × (ℤ/g)ˣ : image of Δ]`.** -/
theorem card_cuspOrbit_gammaDelta (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) :
    Nat.card ((gammaDelta N Δ).map sl2zToPSL2R).CuspOrbit =
      ∑ g : N.divisors, (Δ.map (labelHom g)).index := by
  have hfin (g : N.divisors) : Finite ((ZMod (N / g))ˣ × (ZMod g)ˣ) := by
    have : NeZero (g : ℕ) := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors g.property)⟩
    have : NeZero (N / g) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N)
      (Nat.dvd_of_mem_divisors g.property)) (NeZero.pos (g : ℕ))).ne'⟩
    infer_instance
  have hs := (gammaDelta N Δ).cuspOrbitOfSL2Z_surjective
  let f : ((gammaDelta N Δ).map sl2zToPSL2R).CuspOrbit →
      Σ g : N.divisors, ((ZMod (N / g))ˣ × (ZMod g)ˣ) ⧸ (Δ.map (labelHom g)) :=
    fun C ↦ cuspKey Δ (gamma1CuspLabel N (Function.surjInv hs C))
  have hf : Function.Bijective f := by
    constructor
    · intro C D hCD
      obtain ⟨w, hw, hl⟩ := (cuspKey_eq_iff _ _).mp hCD
      rw [← Function.surjInv_eq hs C, ← Function.surjInv_eq hs D]
      exact (cuspOrbitOfSL2Z_gammaDelta_eq_iff hneg _ _).mpr ⟨w, hw, hl⟩
    · rintro ⟨g, p⟩
      obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨γ, hγ⟩ := gamma1CuspLabel_surjective (N := N) ⟨g, p⟩
      refine ⟨(gammaDelta N Δ).cuspOrbitOfSL2Z γ, ?_⟩
      have := Function.surjInv_eq hs ((gammaDelta N Δ).cuspOrbitOfSL2Z γ)
      obtain ⟨w, hw, hl⟩ := (cuspOrbitOfSL2Z_gammaDelta_eq_iff hneg _ _).mp this
      have hk := (cuspKey_eq_iff (Δ := Δ) _ _).mpr ⟨w, hw, hl⟩
      change cuspKey Δ _ = _
      rw [hk, hγ]
      rfl
  rw [Nat.card_eq_of_bijective f hf, Nat.card_sigma]
  rfl

end Cusps

/-! ### The genus formula -/

/-- **Genus of `X_Δ(N)` for `-1 ∈ Δ`:**
`12 g + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + [SL₂(ℤ) : Γ₀(N)] [(ℤ/N)ˣ : Δ]` with the three counts above. -/
theorem twelve_mul_genus_gammaDelta (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) :
    12 * Analytic.genus (gammaDelta N Δ) +
        3 * (Nat.card {u : Δ // P2 ((u : (ZMod N)ˣ) : ZMod N)} * Δ.index) +
        4 * (Nat.card {u : Δ // P3 ((u : (ZMod N)ˣ) : ZMod N)} * Δ.index) +
        6 * ∑ g : N.divisors, (Δ.map (labelHom g)).index =
      12 + (Gamma0 N).index * Δ.index := by
  have h := (gammaDelta N Δ).twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
  rw [withCenter_gammaDelta hneg, index_gammaDelta, card_orderTwoElliptic_gammaDelta hneg,
    card_orderThreeElliptic_gammaDelta hneg, card_cuspOrbit_gammaDelta hneg] at h
  exact h

/-! ### Residue masks

A subgroup `Δ ≤ (ℤ/N)ˣ` is keyed by the natural number `m` whose bit `n < N` is set exactly when
the residue `n` lies in `Δ`. -/

/-- Residues `n < N` with bit `n` set in `m`. -/
def bitsL (N m : ℕ) : List ℕ := (List.range N).filter (fun n => m.testBit n)

/-- Validity of a mask: below `2^N`, contains `1` and `-1`, consists of units, closed under
multiplication. -/
def validB (N m : ℕ) : Bool :=
  decide (m < 2 ^ N) && m.testBit (1 % N) && m.testBit (N - 1) &&
    (bitsL N m).all (fun a => Nat.gcd a N == 1 && (bitsL N m).all (fun b => m.testBit (a * b % N)))

section MaskSpec

variable {N m : ℕ} (h : validB N m = true)
include h

theorem validB_lt : m < 2 ^ N := by
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1
theorem validB_one : m.testBit (1 % N) = true := by
  simp only [validB, Bool.and_eq_true] at h; exact h.1.1.2
theorem validB_neg : m.testBit (N - 1) = true := by
  simp only [validB, Bool.and_eq_true] at h; exact h.1.2
theorem validB_cop {a : ℕ} (ha : a < N) (hb : m.testBit a = true) : Nat.Coprime a N := by
  simp only [validB, Bool.and_eq_true, List.all_eq_true, bitsL, List.mem_filter, List.mem_range,
    beq_iff_eq] at h
  exact (h.2 a ⟨ha, hb⟩).1
theorem validB_mul {a b : ℕ} (ha : a < N) (hb : b < N) (ha' : m.testBit a = true)
    (hb' : m.testBit b = true) : m.testBit (a * b % N) = true := by
  simp only [validB, Bool.and_eq_true, List.all_eq_true, bitsL, List.mem_filter, List.mem_range,
    beq_iff_eq] at h
  exact (h.2 a ⟨ha, ha'⟩).2 b ⟨hb, hb'⟩

end MaskSpec

variable {N : ℕ} [NeZero N]

/-- The submonoid of units whose residue bit is set. -/
def maskMon (m : ℕ) (h : validB N m = true) : Submonoid (ZMod N)ˣ where
  carrier := {u | m.testBit (u : ZMod N).val}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Units.val_mul, ZMod.val_mul] at *
    exact validB_mul h (ZMod.val_lt _) (ZMod.val_lt _) ha hb
  one_mem' := by
    simp only [Set.mem_setOf_eq, Units.val_one, ZMod.val_one_eq_one_mod]; exact validB_one h

/-- **The subgroup keyed by a valid mask.** -/
def maskSub (m : ℕ) (h : validB N m = true) : Subgroup (ZMod N)ˣ :=
  { maskMon m h with
    inv_mem' := by
      intro u hu
      have hn := orderOf_pos u
      have hinv : u⁻¹ = u ^ (orderOf u - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hn, pow_orderOf_eq_one]
      rw [hinv]
      exact (maskMon m h).pow_mem hu _ }

theorem mem_maskSub {m : ℕ} {h : validB N m = true} {u : (ZMod N)ˣ} :
    u ∈ maskSub m h ↔ m.testBit (u : ZMod N).val = true := Iff.rfl

theorem neg_one_mem_maskSub {m : ℕ} (h : validB N m = true) : (-1 : (ZMod N)ˣ) ∈ maskSub m h := by
  rw [mem_maskSub, Units.val_neg, Units.val_one]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos N)).symm⟩
  rw [ZMod.val_neg_one]
  simpa using validB_neg h

/-- **Counting through masks.** -/
theorem card_units_mask (m : ℕ) (h : validB N m = true) (q : ℕ → Bool) :
    Nat.card {u : (ZMod N)ˣ // m.testBit (u : ZMod N).val = true ∧ q (u : ZMod N).val = true} =
      ((Finset.range N).filter (fun n => m.testBit n && q n)).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun u => ⟨(u.1 : ZMod N).val, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (ZMod.val_lt _), by simp [u.2.1, u.2.2]⟩⟩
      invFun := fun n => ⟨ZMod.unitOfCoprime n.1 (validB_cop h
          (Finset.mem_range.mp (Finset.mem_filter.mp n.2).1)
          (by have := (Finset.mem_filter.mp n.2).2; simp at this; exact this.1)), by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp n.2).1
        have := (Finset.mem_filter.mp n.2).2
        simp only [Bool.and_eq_true] at this
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]
        exact this⟩
      left_inv := fun u => Subtype.ext (Units.ext (by
        simp [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]))
      right_inv := fun n => Subtype.ext (by
        simp [ZMod.coe_unitOfCoprime,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp n.2).1)]) }

/-- Number of set bits below `N`. -/
def sizeB (N m : ℕ) : ℕ := ((Finset.range N).filter (fun n => m.testBit n)).card

theorem card_maskSub (m : ℕ) (h : validB N m = true) : Nat.card (maskSub m h) = sizeB N m := by
  have := card_units_mask m h (fun _ => true)
  simp only [Bool.and_true, and_true] at this
  exact this

theorem maskSub_injective {m m' : ℕ} (h : validB N m = true) (h' : validB N m' = true)
    (he : maskSub m h = maskSub m' h') : m = m' := by
  have key : ∀ {a b : ℕ} (ha : validB N a = true) (hb : validB N b = true),
      maskSub a ha = maskSub b hb → ∀ n, a.testBit n = true → b.testBit n = true := by
    intro a b ha hb hab n hn
    by_cases hlt : n < N
    · have hu : ZMod.unitOfCoprime n (validB_cop ha hlt hn) ∈ maskSub a ha := by
        rw [mem_maskSub, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]; exact hn
      rw [hab, mem_maskSub, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt] at hu
      exact hu
    · rw [Nat.testBit_lt_two_pow ((validB_lt ha).trans_le
        (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hlt)))] at hn
      exact absurd hn (by simp)
  refine Nat.eq_of_testBit_eq fun n => ?_
  by_cases hn : m.testBit n = true
  · rw [hn, key h h' he n hn]
  · have hn' : ¬ m'.testBit n = true := fun hn' => hn (key h' h he.symm n hn')
    simp only [Bool.not_eq_true] at hn hn'
    rw [hn, hn']

/-! ### Counting formulas on masks -/

def e2B (N m : ℕ) : ℕ := ((Finset.range N).filter (fun n => m.testBit n && (n * n + 1) % N == 0)).card
def e3B (N m : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => m.testBit n && (n * n - n + 1) % N == 0)).card
def kerB (N m g : ℕ) : ℕ :=
  ((Finset.range N).filter
    (fun n => m.testBit n && (n % (N / g) == 1 % (N / g) && n % g == 1 % g))).card

theorem natCast_eq_zero_iff_mod {n : ℕ} : ((n : ZMod N)) = 0 ↔ n % N = 0 := by
  rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff', Nat.zero_mod]

theorem card_P2 (m : ℕ) (h : validB N m = true) :
    Nat.card {u : maskSub m h // P2 ((u : (ZMod N)ˣ) : ZMod N)} = e2B N m := by
  refine (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ maskSub m h)
    (fun u : (ZMod N)ˣ => P2 (u : ZMod N)))).trans ?_
  rw [e2B, ← card_units_mask m h (fun n => (n * n + 1) % N == 0)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_)
  rw [mem_maskSub, P2, beq_iff_eq]
  conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod N)]
  rw [← natCast_eq_zero_iff_mod]; push_cast; ring_nf
  rw [ZMod.val_natCast_of_lt (ZMod.val_lt _)]

theorem card_P3 (m : ℕ) (h : validB N m = true) :
    Nat.card {u : maskSub m h // P3 ((u : (ZMod N)ˣ) : ZMod N)} = e3B N m := by
  refine (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ maskSub m h)
    (fun u : (ZMod N)ˣ => P3 (u : ZMod N)))).trans ?_
  rw [e3B, ← card_units_mask m h (fun n => (n * n - n + 1) % N == 0)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_)
  rw [mem_maskSub, P3, beq_iff_eq]
  conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod N)]
  rw [← natCast_eq_zero_iff_mod, Nat.cast_add, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul,
    Nat.cast_one, sq, ZMod.val_natCast_of_lt (ZMod.val_lt _)]

theorem card_units (N : ℕ) [NeZero N] : Nat.card (ZMod N)ˣ = Nat.totient N := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem index_maskSub (m : ℕ) (h : validB N m = true) :
    (maskSub m h).index = Nat.totient N / sizeB N m := by
  have := (maskSub m h).card_mul_index
  rw [card_maskSub, card_units] at this
  have hpos : 0 < sizeB N m := by
    rw [← card_maskSub m h]; exact Nat.card_pos
  rw [← this, Nat.mul_div_cancel_left _ hpos]

theorem index_map_labelHom (m : ℕ) (h : validB N m = true) (g : N.divisors) :
    ((maskSub m h).map (labelHom g)).index =
      (Nat.totient (N / g) * Nat.totient g) / (sizeB N m / kerB N m g) := by
  have hg0 : NeZero (g : ℕ) := ⟨Nat.ne_of_gt (Nat.pos_of_mem_divisors g.property)⟩
  have hNg : NeZero (N / g) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N)
    (Nat.dvd_of_mem_divisors g.property)) (NeZero.pos (g : ℕ))).ne'⟩
  set Δ := maskSub m h
  set f := (labelHom g).comp Δ.subtype
  have hrange : f.range = Δ.map (labelHom g) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hker : Nat.card f.ker = kerB N m g := by
    rw [kerB, ← card_units_mask m h
      (fun n => n % (N / g) == 1 % (N / g) && n % g == 1 % g)]
    refine (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ Δ)
      (fun u => labelHom g u = 1))).trans (Nat.card_congr (Equiv.subtypeEquivRight fun u => ?_))
    rw [mem_maskSub, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    refine and_congr Iff.rfl ?_
    simp only [labelHom, MonoidHom.prod_apply, Prod.ext_iff, Prod.fst_one, Prod.snd_one,
      Units.ext_iff, ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val]
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', ← Nat.cast_one (R := ZMod (g : ℕ)),
      ZMod.natCast_eq_natCast_iff']
  have h1 := f.ker.card_mul_index
  rw [Subgroup.index_ker, hrange, hker, card_maskSub] at h1
  have h2 := (Δ.map (labelHom g)).card_mul_index
  rw [Nat.card_prod, card_units, card_units] at h2
  have hkpos : 0 < kerB N m g := by rw [← hker]; exact Nat.card_pos
  have hK : Nat.card (Δ.map (labelHom g)) = sizeB N m / kerB N m g := by
    rw [← h1, Nat.mul_div_cancel_left _ hkpos]
  have hKpos : 0 < Nat.card (Δ.map (labelHom g)) := Nat.card_pos
  rw [← hK, ← h2, Nat.mul_div_cancel_left _ hKpos]

/-! ### The index of `Γ₀(N)` -/

/-- Kernel-friendly primality. -/
def isPrimeB (p : ℕ) : Bool := 2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

theorem isPrimeB_iff (p : ℕ) : isPrimeB p = true ↔ p.Prime := by
  rw [Nat.prime_def_lt', isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine and_congr Iff.rfl ⟨fun H d h2 hd hdvd => ?_, fun H d hd => ?_⟩
  · have := H d (List.mem_range.mpr hd)
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
    rcases this with h | h
    · omega
    · exact h (Nat.mod_eq_zero_of_dvd hdvd)
  · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    by_cases h2 : d < 2
    · exact Or.inl h2
    · exact Or.inr fun h0 => H d (by omega) (List.mem_range.mp hd) (Nat.dvd_of_mod_eq_zero h0)

def primesB (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter (fun p => isPrimeB p && N % p == 0)

theorem primesB_eq (N : ℕ) [NeZero N] : primesB N = N.primeFactors := by
  ext p
  simp only [primesB, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, isPrimeB_iff,
    beq_iff_eq, Nat.mem_primeFactors]
  constructor
  · rintro ⟨-, hp, hd⟩; exact ⟨hp, Nat.dvd_of_mod_eq_zero hd, NeZero.ne N⟩
  · rintro ⟨hp, hd, -⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (NeZero.pos N) hd), hp, Nat.mod_eq_zero_of_dvd hd⟩

/-- `ψ(N) = N ∏_{p ∣ N} (1 + 1/p)`. -/
def psiB (N : ℕ) : ℕ := N * (∏ p ∈ primesB N, (p + 1)) / ∏ p ∈ primesB N, p

theorem index_Gamma0_eq_psiB (N : ℕ) [NeZero N] : (Gamma0 N).index = psiB N := by
  have h := Gamma0_index_mul_prod_primeFactors (N := N)
  rw [psiB, primesB_eq, ← h, Nat.mul_div_cancel _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).pos)]

/-! ### Genus of a mask -/

/-- The cusp count `ε∞` of the subgroup keyed by `m` of size `s`. -/
def cuspB (N m s : ℕ) : ℕ := ∑ g ∈ N.divisors, (Nat.totient (N / g) * Nat.totient g) / (s / kerB N m g)

/-- **`12 g(X_Δ(N)) + 3 ε₂ + 4 ε₃ + 6 ε∞ = 12 + ψ(N) [(ℤ/N)ˣ : Δ]` on masks.** -/
theorem twelve_mul_genus_maskSub (m : ℕ) (h : validB N m = true) :
    12 * Analytic.genus (gammaDelta N (maskSub m h)) +
        3 * (e2B N m * (Nat.totient N / sizeB N m)) +
        4 * (e3B N m * (Nat.totient N / sizeB N m)) + 6 * cuspB N m (sizeB N m) =
      12 + psiB N * (Nat.totient N / sizeB N m) := by
  have H := twelve_mul_genus_gammaDelta N (maskSub m h) (neg_one_mem_maskSub h)
  rw [card_P2, card_P3, index_maskSub, index_Gamma0_eq_psiB] at H
  rw [← H, cuspB, ← Finset.sum_coe_sort N.divisors]
  congr 2
  exact Finset.sum_congr rfl fun g _ => (index_map_labelHom m h g).symm

/-- `genus ≥ 2`, decided on a mask of size `s`. -/
def genusTwoB (N m s : ℕ) : Bool :=
  decide (24 + 3 * (e2B N m * (Nat.totient N / s)) + 4 * (e3B N m * (Nat.totient N / s)) +
    6 * cuspB N m s ≤ 12 + psiB N * (Nat.totient N / s))

theorem two_le_genus_maskSub_iff (m : ℕ) (h : validB N m = true) :
    2 ≤ Analytic.genus (gammaDelta N (maskSub m h)) ↔ genusTwoB N m (sizeB N m) = true := by
  have H := twelve_mul_genus_maskSub m h
  rw [genusTwoB, decide_eq_true_eq]
  omega

/-! ### The enumerator -/

def setBit (m n : ℕ) : ℕ := m ||| (1 <<< n)
/-- Mask of `S · y`. -/
def mulMask (N m y : ℕ) : ℕ := (bitsL N m).foldl (fun acc b => setBit acc (b * y % N)) 0
/-- Mask of `S · ⟨x⟩`, adding cosets `S x^j` until `x^j ∈ S`; also returns the coset masks
`S x^j` for `j = k - 1, …, 1`, where `k` is the order of `x` modulo `S`. -/
def joinCosets (N m x : ℕ) : ℕ → ℕ → List ℕ → ℕ → ℕ × List ℕ
  | 0, acc, cs, _ => (acc, cs)
  | f + 1, acc, cs, y =>
    if m.testBit y then (acc, cs) else
      let c := mulMask N m y
      joinCosets N m x f (acc ||| c) (c :: cs) (y * x % N)
/-- Union of the cosets `S x^j` with `gcd(j, k) = 1`: the units `u` with `S ⊔ ⟨u⟩ = S ⊔ ⟨x⟩`. -/
def genMask (cs : List ℕ) : ℕ :=
  (cs.zip (List.range' 1 cs.length).reverse).foldl
    (fun acc p => if Nat.gcd p.2 (cs.length + 1) == 1 then acc ||| p.1 else acc) 0
def unitsL (N : ℕ) : List ℕ := (List.range N).filter (fun n => Nat.gcd n N == 1)
/-- One BFS step from `m`: join with every unit, skipping units already known to give a join
computed from `m`. -/
def bfsStep (N : ℕ) (U acc : List ℕ) (m : ℕ) (nw : List ℕ) : List ℕ :=
  (U.foldl (fun (st : List ℕ × ℕ) x =>
    if m.testBit x || st.2.testBit x then st else
    let jc := joinCosets N m x N m [] (x % N)
    (if acc.contains jc.1 || st.1.contains jc.1 then st.1 else jc.1 :: st.1,
      st.2 ||| genMask jc.2)) (nw, 0)).1
/-- Breadth-first closure of `{±1}` under joins with cyclic subgroups. -/
def bfs (N : ℕ) (U : List ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, acc, _ => acc
  | f + 1, acc, front =>
    let new := front.foldl (fun nw m => bfsStep N U acc m nw) []
    if new.isEmpty then acc else bfs N U f (acc ++ new) new
def baseMask (N : ℕ) : ℕ := setBit (setBit 0 (1 % N)) (N - 1)
/-- **The enumerator**: candidate masks of the signed subgroups of `(ℤ/N)ˣ`, with their sizes.
Nothing about it is trusted; `checkB` certifies its output. -/
def enumL (N : ℕ) : List (ℕ × ℕ) :=
  (bfs N (unitsL N) N [baseMask N] [baseMask N]).map (fun m => (m, sizeB N m))

/-! ### The certificate check -/

/-- The primes up to `200` (see `mem_smallPrimes`). -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
    197, 199]

theorem mem_smallPrimes {p : ℕ} (hp : p.Prime) (h : p ≤ 200) : p ∈ smallPrimes := by
  have key : ∀ q < 201, isPrimeB q = true → q ∈ smallPrimes := by decide +kernel
  exact key p (by omega) ((isPrimeB_iff p).mpr hp)

/-- Order certificate: `x` has order exactly `k` modulo `S` (`x^k ∈ S`, `x^{k/p} ∉ S` for every
prime `p ∣ k`); restricted to `k ≤ 200`. -/
def orderCertB (N m x k : ℕ) : Bool :=
  decide (0 < k) && decide (k ≤ 200) && m.testBit (x ^ k % N) &&
    smallPrimes.all (fun p => k % p != 0 || !m.testBit (x ^ (k / p) % N))

/-- `S ⊔ ⟨x⟩` is an entry of `L`: an entry containing `S` and `x` whose size is `k |S|`, where `x`
has order `k` modulo `S`. -/
def joinOK (N : ℕ) (L : List (ℕ × ℕ)) (m s x : ℕ) : Bool :=
  L.any (fun e => (m &&& e.1 == m) && e.1.testBit x && e.2 % s == 0 && orderCertB N m x (e.2 / s))
/-- The certificate: entries valid with correct sizes and no repeats, `{±1}` present, and closure
under joins with every unit. -/
def checkB (N : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  L.all (fun e => validB N e.1 && e.2 == sizeB N e.1) && decide L.Nodup &&
    L.any (fun e => e.1 == baseMask N) &&
    (List.range N).all (fun n => !(baseMask N).testBit n || n == 1 || n == N - 1) &&
    L.all (fun e => (unitsL N).all (fun x => e.1.testBit x || joinOK N L e.1 e.2 x))

/-- `|H| k ≤ |H ⊔ ⟨x⟩|` when `x, …, x^{k-1} ∉ H`. -/
theorem card_mul_le_card_sup {G : Type*} [Group G] [Finite G] (H : Subgroup G) (x : G) (k : ℕ)
    (hk : ∀ t, 1 ≤ t → t < k → x ^ t ∉ H) :
    Nat.card H * k ≤ Nat.card (H ⊔ Subgroup.zpowers x : Subgroup G) := by
  let f : H × Fin k → (H ⊔ Subgroup.zpowers x : Subgroup G) := fun p =>
    ⟨p.1 * x ^ (p.2 : ℕ), Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2)
      (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))⟩
  have hf : Function.Injective f := by
    rintro ⟨d, i⟩ ⟨d', j⟩ hij
    have e : (d : G) * x ^ (i : ℕ) = d' * x ^ (j : ℕ) := congrArg Subtype.val hij
    have key : ∀ (a b : H) (p q : Fin k), (p : ℕ) ≤ q → (a : G) * x ^ (p : ℕ) = b * x ^ (q : ℕ) →
        a = b ∧ p = q := by
      intro a b p q hpq hab
      have hx : x ^ ((q : ℕ) - p) = (b : G)⁻¹ * a := by
        rw [pow_sub _ hpq, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hab, mul_assoc, mul_inv_cancel,
          mul_one]
      have hpq' : (p : ℕ) = q := by
        by_contra hne
        exact hk ((q : ℕ) - p) (by omega) (by omega)
          (hx ▸ H.mul_mem (H.inv_mem b.2) a.2)
      refine ⟨Subtype.ext ?_, Fin.ext hpq'⟩
      rw [hpq'] at hab
      exact mul_right_cancel hab
    rcases le_total (i : ℕ) j with hle | hle
    · obtain ⟨h1, h2⟩ := key d d' i j hle e
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := key d' d j i hle e.symm
      rw [h1, h2]
  have := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at this

/-- If `x^k ∈ H` and `x^{k/p} ∉ H` for every prime `p ∣ k`, then `x^t ∉ H` for `1 ≤ t < k`. -/
theorem pow_not_mem_of_orderCert {G : Type*} [CommGroup G] (H : Subgroup G) (x : G) {k : ℕ}
    (hk : 0 < k) (hxk : x ^ k ∈ H) (hp : ∀ p, p.Prime → p ∣ k → x ^ (k / p) ∉ H) :
    ∀ t, 1 ≤ t → t < k → x ^ t ∉ H := by
  have h1 : (x : G ⧸ H) ^ k = 1 := by
    rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hxk
  have h2 : ∀ p : ℕ, p.Prime → p ∣ k → (x : G ⧸ H) ^ (k / p) ≠ 1 := by
    intro p hp' hpk h
    rw [← QuotientGroup.mk_pow] at h
    exact hp p hp' hpk ((QuotientGroup.eq_one_iff _).mp h)
  have hord : orderOf (x : G ⧸ H) = k := by
    first
    | exact orderOf_eq_of_pow_and_pow_div_prime hk h1 h2
    | exact orderOf_eq_of_pow_and_pow_div_prime h1 h2
  intro t ht1 htk ht
  have : k ∣ t := by
    rw [← hord, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ht
  exact absurd (Nat.le_of_dvd (by omega) this) (by omega)

section Check

variable {L : List (ℕ × ℕ)} (hc : checkB N L = true)
include hc

theorem checkB_valid {e : ℕ × ℕ} (he : e ∈ L) : validB N e.1 = true := by
  simp only [checkB, Bool.and_eq_true, List.all_eq_true] at hc
  exact (hc.1.1.1.1 e he).1

theorem checkB_size {e : ℕ × ℕ} (he : e ∈ L) : e.2 = sizeB N e.1 := by
  simp only [checkB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  exact (hc.1.1.1.1 e he).2

theorem checkB_nodup : L.Nodup := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1.1.2

/-- Joining an entry with a cyclic subgroup gives an entry. -/
theorem checkB_join {e : ℕ × ℕ} (he : e ∈ L) (x : (ZMod N)ˣ) :
    ∃ e' ∈ L, ∃ h' : validB N e'.1 = true,
      maskSub e'.1 h' = maskSub e.1 (checkB_valid hc he) ⊔ Subgroup.zpowers x := by
  have hv := checkB_valid hc he
  set xn := (x : ZMod N).val
  have hxU : xn ∈ unitsL N := by
    simp only [unitsL, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime x⟩
  have hc' := hc
  simp only [checkB, Bool.and_eq_true, List.all_eq_true] at hc'
  have hx := hc'.2 e he xn hxU
  simp only [Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · refine ⟨e, he, hv, ?_⟩
    exact (sup_eq_left.mpr ((Subgroup.zpowers_le).mpr hx)).symm
  · simp only [joinOK, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hx
    obtain ⟨e', he', ⟨⟨hsub, hxe'⟩, hdvd⟩, hcert⟩ := hx
    simp only [orderCertB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcert
    obtain ⟨⟨⟨hk0, hk200⟩, hxk⟩, hprimes⟩ := hcert
    generalize hkdef : e'.2 / e.2 = k at hk0 hk200 hxk hprimes
    have hmul : e.2 * k = e'.2 := by
      rw [← hkdef]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)
    have hv' := checkB_valid hc he'
    refine ⟨e', he', hv', ?_⟩
    have hval : ∀ t : ℕ, ((x ^ t : (ZMod N)ˣ) : ZMod N).val = xn ^ t % N := by
      intro t
      rw [Units.val_pow_eq_pow_val, ← ZMod.natCast_zmod_val (x : ZMod N), ← Nat.cast_pow,
        ZMod.val_natCast]
    have hle : maskSub e.1 hv ⊔ Subgroup.zpowers x ≤ maskSub e'.1 hv' := by
      refine sup_le (fun u hu => ?_) ((Subgroup.zpowers_le).mpr hxe')
      rw [mem_maskSub] at hu ⊢
      have := congrArg (fun m => Nat.testBit m (u : ZMod N).val) hsub
      simp only [Nat.testBit_and, hu, Bool.true_and] at this
      exact this
    refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
    rw [card_maskSub, ← checkB_size hc he', ← hmul, checkB_size hc he, ← card_maskSub e.1 hv]
    refine card_mul_le_card_sup _ x _ (pow_not_mem_of_orderCert _ x hk0 ?_ ?_)
    · rw [mem_maskSub, hval]; exact hxk
    · intro p hp hpk hmem
      rw [mem_maskSub, hval] at hmem
      rcases hprimes p (mem_smallPrimes hp ((Nat.le_of_dvd hk0 hpk).trans hk200)) with h | h
      · exact h (Nat.mod_eq_zero_of_dvd hpk)
      · rw [hmem] at h; exact absurd h (by decide)

/-- **Completeness of the certified list**: every signed subgroup is keyed by an entry. -/
theorem checkB_complete (hN : 2 ≤ N) (Δ : Subgroup (ZMod N)ˣ) (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) :
    ∃ e ∈ L, ∃ h : validB N e.1 = true, maskSub e.1 h = Δ := by
  have hc' := hc
  simp only [checkB, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq] at hc'
  obtain ⟨b, hb, hbm⟩ := hc'.1.1.2
  have hbase := hc'.1.2
  have hbv := checkB_valid hc hb
  set B := maskSub b.1 hbv
  have hBΔ : B ≤ Δ := by
    intro u hu
    rw [mem_maskSub, hbm] at hu
    have := hbase (u : ZMod N).val (List.mem_range.mpr (ZMod.val_lt _))
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, hu] at this
    rcases this with ((h0 | h1) | h2)
    · exact absurd h0 (by decide)
    · have : u = 1 := by
        refine Units.ext (ZMod.val_injective N ?_)
        rw [h1, Units.val_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
      rw [this]; exact Δ.one_mem
    · have : u = -1 := by
        obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
        refine Units.ext (ZMod.val_injective _ ?_)
        rw [h2, Units.val_neg, Units.val_one, ZMod.val_neg_one]; rfl
      rw [this]; exact hneg
  have key : ∀ s : Finset (ZMod N)ˣ, ∃ e ∈ L, ∃ h : validB N e.1 = true,
      maskSub e.1 h = Subgroup.closure (s : Set (ZMod N)ˣ) ⊔ B := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨b, hb, hbv, by rw [Finset.coe_empty, Subgroup.closure_empty, bot_sup_eq]⟩
    | insert x s _ ih =>
      obtain ⟨e, he, hv, heq⟩ := ih
      obtain ⟨e', he', hv', heq'⟩ := checkB_join hc he x
      refine ⟨e', he', hv', ?_⟩
      rw [heq', heq, Finset.coe_insert, Set.insert_eq, Subgroup.closure_union,
        ← Subgroup.zpowers_eq_closure]
      ac_rfl
  obtain ⟨e, he, hv, heq⟩ := key (Set.toFinite (Δ : Set (ZMod N)ˣ)).toFinset
  refine ⟨e, he, hv, ?_⟩
  rw [heq, Set.Finite.coe_toFinset, Subgroup.closure_eq, sup_eq_left.mpr hBΔ]

/-- **The level count from a certificate.** -/
theorem card_signed_genus_two (hN : 2 ≤ N) :
    Nat.card {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ ∧
      2 ≤ Analytic.genus (gammaDelta N Δ)} =
      (L.filter (fun e => genusTwoB N e.1 e.2)).length := by
  have hnd := (checkB_nodup hc).filter (fun e => genusTwoB N e.1 e.2)
  set l := L.filter (fun e => genusTwoB N e.1 e.2)
  have hmem : ∀ {e}, e ∈ l ↔ e ∈ L ∧ genusTwoB N e.1 e.2 = true := by
    intro e; simp [l, List.mem_filter]
  have hcard : Nat.card {e // e ∈ l} = l.length := by
    rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun e => List.mem_toFinset.symm)
  rw [← hcard]
  symm
  let F : {e // e ∈ l} → {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ ∧
      2 ≤ Analytic.genus (gammaDelta N Δ)} := fun e =>
    ⟨maskSub e.1.1 (checkB_valid hc (hmem.mp e.2).1), neg_one_mem_maskSub _, by
      rw [two_le_genus_maskSub_iff, ← checkB_size hc (hmem.mp e.2).1]
      exact (hmem.mp e.2).2⟩
  refine Nat.card_eq_of_bijective F ⟨fun e e' hee => ?_, fun Δ => ?_⟩
  · have h1 := maskSub_injective _ _ (congrArg Subtype.val hee)
    have h2 : e.1.2 = e'.1.2 := by
      rw [checkB_size hc (hmem.mp e.2).1, checkB_size hc (hmem.mp e'.2).1, h1]
    exact Subtype.ext (Prod.ext h1 h2)
  · obtain ⟨e, he, hv, heq⟩ := checkB_complete hc hN Δ.1 Δ.2.1
    have hg := Δ.2.2
    rw [← heq, two_le_genus_maskSub_iff, ← checkB_size hc he] at hg
    exact ⟨⟨e, hmem.mpr ⟨he, hg⟩⟩, Subtype.ext heq⟩

end Check

/-! ### Levels `13 ≤ N ≤ 200` -/

/-- Number of certified entries of genus `≥ 2` at level `N`. -/
def countB (N : ℕ) : ℕ := ((enumL N).filter (fun e => genusTwoB N e.1 e.2)).length

/-- **Level table** keyed by residues: the residue lists of the signed subgroups of genus `≥ 2`. -/
def genusTwoTable (N : ℕ) : List (List ℕ) :=
  ((enumL N).filter (fun e => genusTwoB N e.1 e.2)).map (fun e => bitsL N e.1)

/-- The per-level counts of signed subgroups of genus `≥ 2` for `N = 13, …, 200` (entry `N - 13`);
certified by `levelOK`. -/
def countTable : List ℕ :=
  [1, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3, 2, 4, 1, 4, 4, 3, 4, 2, 4, 4, 6, 3, 6, 3, 6, 8, 6, 4, 4, 4,
    6, 2, 2, 8, 3, 4, 5, 6, 4, 3, 6, 10, 6, 4, 2, 8, 8, 4, 12, 5, 16, 4, 4, 5, 4, 6, 4, 10, 9, 6, 6,
    6, 8, 6, 4, 15, 4, 6, 2, 10, 14, 4, 6, 10, 6, 6, 18, 4, 8, 2, 9, 11, 10, 4, 8, 6, 6, 5, 4, 16,
    16, 4, 2, 6, 8, 6, 9, 16, 8, 6, 6, 6, 18, 2, 10, 27, 4, 8, 8, 8, 6, 12, 6, 6, 8, 16, 4, 10, 20,
    4, 9, 14, 6, 4, 4, 16, 4, 4, 12, 16, 16, 9, 8, 9, 4, 6, 6, 15, 10, 8, 12, 16, 8, 4, 6, 22, 8, 4,
    5, 8, 16, 2, 2, 32, 8, 14, 20, 8, 4, 6, 12, 16, 4, 6, 2, 16, 12, 18, 12, 10, 24, 8, 10, 4, 20,
    9, 4, 14, 12, 10, 30, 8, 6, 8, 6, 16]

/-- The certificate for a list `L` at level `N`, with genus-`≥ 2` count `c`. -/
def levelCheck (N : ℕ) (L : List (ℕ × ℕ)) (c : ℕ) : Bool :=
  checkB N L && (L.filter (fun e => genusTwoB N e.1 e.2)).length == c

/-- The certificate at level `N` for the enumerator output and the tabulated count. -/
def levelOK (N : ℕ) : Bool := levelCheck N (enumL N) (countTable.getD (N - 13) 0)

theorem checkB_of_levelOK {N : ℕ} (h : levelOK N = true) : checkB N (enumL N) = true := by
  simp only [levelOK, levelCheck, Bool.and_eq_true] at h; exact h.1

theorem countB_of_levelOK {N : ℕ} (h : levelOK N = true) :
    countB N = countTable.getD (N - 13) 0 := by
  simp only [levelOK, levelCheck, Bool.and_eq_true, beq_iff_eq] at h; exact h.2

theorem levelOK_of_chunk {a k N : ℕ} (h : (List.range' a k).all levelOK = true) (h1 : a ≤ N)
    (h2 : N < a + k) : levelOK N = true :=
  List.all_eq_true.mp h N (List.mem_range'_1.mpr ⟨h1, h2⟩)

/-! Kernel evaluation of the certificate, in chunks of levels (checked in parallel). -/

set_option maxHeartbeats 0 in
theorem levelOK_13_90 : (List.range' 13 78).all levelOK = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem levelOK_91_120 : (List.range' 91 30).all levelOK = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem levelOK_121_140 : (List.range' 121 20).all levelOK = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem levelOK_141_155 : (List.range' 141 15).all levelOK = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem levelOK_156_170 : (List.range' 156 15).all levelOK = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem levelOK_171_180 : (List.range' 171 10).all levelOK = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem levelOK_181_190 : (List.range' 181 10).all levelOK = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem levelOK_191_200 : (List.range' 191 10).all levelOK = true := by decide +kernel

/-- **The certificate holds at every level `13 ≤ N ≤ 200`.** -/
theorem levelOK_of_mem {N : ℕ} (h1 : 13 ≤ N) (h2 : N ≤ 200) : levelOK N = true := by
  by_cases a : N < 91
  · exact levelOK_of_chunk levelOK_13_90 h1 (by omega)
  by_cases b : N < 121
  · exact levelOK_of_chunk levelOK_91_120 (by omega) (by omega)
  by_cases c : N < 141
  · exact levelOK_of_chunk levelOK_121_140 (by omega) (by omega)
  by_cases d : N < 156
  · exact levelOK_of_chunk levelOK_141_155 (by omega) (by omega)
  by_cases e : N < 171
  · exact levelOK_of_chunk levelOK_156_170 (by omega) (by omega)
  by_cases f : N < 181
  · exact levelOK_of_chunk levelOK_171_180 (by omega) (by omega)
  by_cases g : N < 191
  · exact levelOK_of_chunk levelOK_181_190 (by omega) (by omega)
  · exact levelOK_of_chunk levelOK_191_200 (by omega) (by omega)

/-- The tabulated counts sum to `1449`. -/
theorem countTable_sum : ∑ N ∈ Finset.Icc 13 200, countTable.getD (N - 13) 0 = 1449 := by
  decide +kernel

/-- The tabulated counts for `13 ≤ N ≤ 90` sum to `386`. -/
theorem countTable_sum_90 : ∑ N ∈ Finset.Icc 13 90, countTable.getD (N - 13) 0 = 386 := by
  decide +kernel

/-- **The number of signed subgroups `-1 ∈ Δ ≤ (ℤ/N)ˣ` with `g(X_Δ(N)) ≥ 2`.** (For `N ≥ 1` the
finite-index instance exists; it is bound here so that the count is defined for every `N`.) -/
noncomputable def genusTwoCount (N : ℕ) : ℕ :=
  Nat.card {Δ : Subgroup (ZMod N)ˣ // (-1 : (ZMod N)ˣ) ∈ Δ ∧
    ∃ _ : (gammaDelta N Δ).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta N Δ)}

/-- **Per-level bridge**: wherever the certificate holds, the actual count equals the certified
count. -/
theorem genusTwoCount_eq_countB (N : ℕ) (h2 : 2 ≤ N) (hc : checkB N (enumL N) = true) :
    genusTwoCount N = countB N := by
  haveI : NeZero N := ⟨by omega⟩
  rw [genusTwoCount, countB, ← card_signed_genus_two hc h2]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun Δ =>
    ⟨fun ⟨h, _, hg⟩ => ⟨h, hg⟩, fun ⟨h, hg⟩ => ⟨h, inferInstance, hg⟩⟩)

/-- **Per-level values** keyed by level: for `13 ≤ N ≤ 200` the number of signed subgroups
`-1 ∈ Δ ≤ (ℤ/N)ˣ` with `g(X_Δ(N)) ≥ 2` is the tabulated count. -/
theorem genusTwoCount_eq_countTable {N : ℕ} (h1 : 13 ≤ N) (h2 : N ≤ 200) :
    genusTwoCount N = countTable.getD (N - 13) 0 := by
  have h := levelOK_of_mem h1 h2
  rw [genusTwoCount_eq_countB N (by omega) (checkB_of_levelOK h), countB_of_levelOK h]

/-- **Levels `13 ≤ N ≤ 90`**: exactly `386` signed subgroups give curves `X_Δ(N)` of genus
`≥ 2`, counted level by level over all subgroups `-1 ∈ Δ ≤ (ℤ/N)ˣ`. -/
theorem result_13_90 : ∑ N ∈ Finset.Icc 13 90, genusTwoCount N = 386 := by
  rw [← countTable_sum_90]
  refine Finset.sum_congr rfl fun N hN => ?_
  have hN' := Finset.mem_Icc.mp hN
  exact genusTwoCount_eq_countTable hN'.1 (by omega)

/-- **Levels `13 ≤ N ≤ 200`**: exactly `1449` signed subgroups `-1 ∈ Δ ≤ (ℤ/N)ˣ` (keyed by
level `N` and residue subgroup `Δ`) give curves `X_Δ(N)` of genus `≥ 2`. -/
theorem result : ∑ N ∈ Finset.Icc 13 200, genusTwoCount N = 1449 := by
  rw [← countTable_sum]
  refine Finset.sum_congr rfl fun N hN => ?_
  have hN' := Finset.mem_Icc.mp hN
  exact genusTwoCount_eq_countTable hN'.1 hN'.2

end Paper60.IndependentWork.GenusEnumeration
