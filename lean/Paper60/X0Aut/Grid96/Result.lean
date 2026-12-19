import Paper60.X0Aut.Grid96.Invariant
import Paper60.X0Aut.Exclude320
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-! # The automorphism group of X₀(96)

The bidegree-(4,4) equation obtained from the nine eta forms rules out
order three. This removes the order 192 alternative from L96.final_pair. -/

namespace Paper60.X0Aut.Grid96
open TauCeti.RiemannSurface MeromorphicFunction
noncomputable section
set_option maxHeartbeats 1300000
local notation "ι" => algebraMap ℂ K
local instance : CharZero K := Algebra.charZero_of_charZero ℂ K

private theorem fixed_square {σ : Aut} (hc : σ^3 = 1) {z : K} (h : σ (σ z) = z) : σ z = z := by
  calc σ z = σ (σ (σ z)) := congrArg σ h.symm
       _ = z := cube_apply hc z

theorem fixed_y {σ : Aut} (hc : σ^3 = 1) : σ y = y := by
  obtain ⟨a,b,c,d,hd,hu⟩ := mobius hc tx (keep_x hc)
  obtain ⟨e,f,g,h,he,hv⟩ := mobius hc ty (keep_y hc)
  obtain ⟨l,hl⟩ := transform hd he hu hv
  have hy : y ≠ 0 := fun h => ty (h ▸ isAlgebraic_zero)
  rcases diagonal_or_swap hd he hl with ⟨rfl,rfl,h8⟩|⟨rfl,rfl⟩
  · have hh : h ≠ 0 := by intro hz; simp [hz] at he
    let m := ι (e / h)
    have hmy : σ y = m*y := by
      simp only [hv, map_zero, zero_mul, zero_add, add_zero, m, map_div₀]
      ring
    have hm : σ m = m := σ.commutes _
    have hm8 : m^8 = 1 := by
      rw [show m = ι (e / h) from rfl, ← map_pow, div_pow, h8,
        div_self (pow_ne_zero _ hh), map_one]
    have hm3 : m^3 = 1 := by
      have eq := cube_apply hc y
      simp only [hmy, map_mul, hm] at eq
      apply mul_right_cancel₀ hy
      linear_combination eq
    have hone : m = 1 := by
      calc m = m^8 * m := by rw [hm8, one_mul]
           _ = (m^3)^3 := by ring
           _ = 1 := by rw [hm3,one_pow]
    rw [hmy, hone, one_mul]
  · have hf : f ≠ 0 := by intro hz; simp [hz] at he
    have hg : g ≠ 0 := by intro hz; simp [hz] at he
    have hf' : ι f ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr hf
    have hg' : ι g ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr hg
    apply fixed_square hc
    simp only [hv, map_zero, zero_mul, zero_add, add_zero, map_div₀, map_mul, AlgEquiv.commutes]
    field_simp

/-- An automorphism of odd order three fixes every root of a quadratic
whose coefficients it fixes. -/
private theorem fixed_root {σ : Aut} (hc : σ^3 = 1) {z u v : K}
    (hu : σ u = u) (hv : σ v = v) (hz : z^2-u*z+v = 0) : σ z = z := by
  have h := congrArg σ hz
  simp only [map_add, map_sub, map_pow, map_mul, map_zero, hu,hv] at h
  have prod : (σ z-z)*(σ z+z-u) = 0 := by linear_combination h - hz
  rcases mul_eq_zero.mp prod with e|e
  · exact sub_eq_zero.mp e
  apply fixed_square hc
  have e' := congrArg σ e
  rw [map_sub,map_add,hu,map_zero] at e'
  linear_combination e' - e

theorem fixed_x {σ : Aut} (hc : σ^3 = 1) : σ x = x := by
  have hx : x ≠ 0 := fun h => tx (h ▸ isAlgebraic_zero)
  have hy : y ≠ 0 := fun h => ty (h ▸ isAlgebraic_zero)
  let u := (1-y^4)/y^2
  let v := (x^2+1)/x
  have hu : σ u = u := by simp only [u,map_div₀,map_sub,map_one,map_pow,fixed_y hc]
  have hv : σ v = v := by
    refine fixed_root (v := -4) hc hu (by rw [map_neg, map_ofNat]) ?_
    unfold u v
    field_simp
    linear_combination model
  refine fixed_root hc hv (map_one σ) ?_
  unfold v
  field_simp
  ring

theorem cube_trivial {σ : Aut} (hc : σ^3 = 1) : σ = 1 := by
  apply TauCeti.IntermediateField.algEquiv_ext_of_adjoin_eq_top generated
  intro z hz
  rcases (show z = x ∨ z = y by simpa using hz) with rfl|rfl
  · exact fixed_x hc
  · exact fixed_y hc

end
end Paper60.X0Aut.Grid96

namespace Paper60.X0Aut
open TauCeti.RiemannSurface

theorem L96.exclude_192 : Nat.card (Analytic.Aut L96.H) ≠ 192 := by
  intro h
  let : CompactSpace L96.X := L96.H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have he : Nat.card (Analytic.Aut L96.H) = Nat.card Grid96.Aut :=
    Nat.card_congr (MeromorphicComparison.comapEquiv (X := L96.X) (Y := L96.X))
  have : Finite Grid96.Aut := OpusBases.X96T.finiteFieldAut
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' (G := Grid96.Aut) 3 (by rw [← he,h]; decide)
  have hg1 := Grid96.cube_trivial (σ := g) (by rw [← hg, pow_orderOf_eq_one])
  rw [hg1, orderOf_one] at hg
  contradiction

theorem L96.card_aut : Nat.card (Analytic.Aut L96.H) = 64 :=
  L96.final_pair.resolve_right L96.exclude_192

/-- X₀(96) has genus nine and exactly 64 automorphisms, all modular. -/
theorem X0_96_full_aut :
    Analytic.genus (gammaDelta 96 ⊤) = 9 ∧ Nat.card (Analytic.Aut (gammaDelta 96 ⊤)) = 64 ∧
      ∀ u : Analytic.Aut (gammaDelta 96 ⊤), Analytic.IsModular u :=
  ⟨Row96Hecke.base_genus, L96.card_aut, L96.all_modular_iff.mpr (by rw [L96.card_aut]; decide)⟩

end Paper60.X0Aut

#print axioms Paper60.X0Aut.Grid96.model
#print axioms Paper60.X0Aut.Grid96.generated
#print axioms Paper60.X0Aut.Grid96.cube_trivial
#print axioms Paper60.X0Aut.L96.exclude_192
#print axioms Paper60.X0Aut.X0_96_full_aut
