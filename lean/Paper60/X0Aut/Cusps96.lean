import Paper60.X0Aut.Level96
import Paper60.X0Aut.Elliptic96
import Paper60.AutomorphismLiftingWork.OrbifoldLift

/-! # The cusps of X₀(96) and its modular Sylow subgroup

All sixteen cusps form one modular orbit. They are exactly the points
fixed by a modular automorphism of order four. Lemma 5.1 (`lem:orbifold`)
therefore makes the modular group self-normalizing. -/
namespace Paper60.X0Aut.L96
open MulAction Subgroup
open OpusBases.X96T (tAut x0 tAut_x0 orderOf_tAut tAut_isModular)
open scoped UpperHalfPlane
noncomputable section

abbrev M := Analytic.modularAutSubgroup H
local instance : Finite (Analytic.Aut H) := OpusBases.X96T.finiteAut

def cusps : Set X := Set.range Subgroup.CompactifiedQuotient.ofCusp

theorem card_cusps : cusps.ncard = 16 := by
  have hi : Function.Injective (Subgroup.CompactifiedQuotient.ofCusp : (Analytic.projectiveGroup H).CuspOrbit → X) :=
    fun _ _ e => Subgroup.CompactifiedQuotient.ofCusp.inj e
  rw [cusps, Set.ncard_range_of_injective hi]
  unfold Analytic.projectiveGroup H
  rw [gammaDelta_top]
  exact NearHurwitzWork.L96.gamma0_cusps

theorem cusp_orbit (x : X) (hx : x ∈ cusps) :
    ∃ a : Analytic.Aut H, a ∈ M ∧ a x0 = x := by
  let : MulAction M X := {
    smul := fun a x => a.val x
    one_smul := fun _ => rfl
    mul_smul := fun _ _ _ => rfl }
  have ho : orbit M x0 ⊆ cusps := by
    rintro y ⟨a,rfl⟩
    obtain ⟨c,hc⟩ := Analytic.modular_preserves_cusps (u := a.val) a.2 (H.cuspOrbitOfSL2Z 1)
    exact ⟨c,hc.symm⟩
  have hs : Nat.card (stabilizer M x0) ≤ 4 := by
    let f : stabilizer M x0 → zpowers tAut := fun a =>
      ⟨a.val.val, OpusBases.X96Inf.hstab _ a.val.2 a.2⟩
    rw [← orderOf_tAut, ← Nat.card_zpowers]
    exact Nat.card_le_card_of_injective f (fun a b e =>
      Subtype.ext (Subtype.ext (congrArg (fun y : zpowers tAut => y.val) e)))
  have ht := Nat.card_congr (orbitProdStabilizerEquivGroup M x0)
  rw [Nat.card_prod, Nat.card_coe_set_eq, show Nat.card M = 64 from modular_card] at ht
  have he : orbit M x0 = cusps := by
    apply Set.eq_of_subset_of_ncard_le ho _ (Set.finite_of_ncard_pos (by rw [card_cusps]; decide))
    rw [card_cusps]
    nlinarith
  rw [← he] at hx
  obtain ⟨a,ha⟩ := hx
  exact ⟨a.val,a.2,ha⟩

theorem conj_fix (a b : Analytic.Aut H) {x : X} (h : b x = x) :
    (a*b*a⁻¹) (a x) = a x := by
  change a (b (a.symm (a x))) = a x
  rw [a.symm_apply_apply, h]

theorem cusp_iff_fixed_four (x : X) :
    x ∈ cusps ↔ ∃ b : Analytic.Aut H, b ∈ M ∧ orderOf b = 4 ∧ b x = x := by
  constructor
  · intro hx
    obtain ⟨a,ha,rfl⟩ := cusp_orbit x hx
    exact ⟨a*tAut*a⁻¹, M.mul_mem (M.mul_mem ha tAut_isModular) (M.inv_mem ha),
      ((MulAut.conj a).orderOf_eq _).trans orderOf_tAut, conj_fix a _ tAut_x0⟩
  · rintro ⟨b,hb,ho,hf⟩
    cases x with
    | ofCusp c => exact ⟨c,rfl⟩
    | ofQuotient q =>
      induction q using Quotient.inductionOn' with
      | h z => exact (Trace96.no_four hb ho z hf).elim

private theorem maps_cusps {a : Analytic.Aut H} (ha : a ∈ normalizer (M : Set (Analytic.Aut H)))
    {x : X} (hx : x ∈ cusps) : a x ∈ cusps := by
  obtain ⟨b,hb,ho,hf⟩ := (cusp_iff_fixed_four x).mp hx
  exact (cusp_iff_fixed_four _).mpr ⟨a*b*a⁻¹, (mem_normalizer_iff.mp ha _).mp hb,
    ((MulAut.conj a).orderOf_eq _).trans ho, conj_fix a b hf⟩

private theorem trivial_stab (z : ℍ) :
    stabilizer (Analytic.projectiveGroup H) z = ⊥ := by
  apply eq_bot_iff.mpr
  intro g hg
  exact mem_bot.mpr (Subtype.ext (Trace96.free g.2 (z := z) hg))

theorem modular_of_cusp_invariance {a : Analytic.Aut H}
    (hf : Set.MapsTo a cusps cusps) (hi : Set.MapsTo a.symm cusps cusps) : a ∈ M := by
  apply modular_of_preserves_cusps_and_orders 96 ⊤ (Subgroup.mem_top _) a
  · intro x
    have he (y : X) : (∃ c, y = Subgroup.CompactifiedQuotient.ofCusp c) ↔ y ∈ cusps :=
      exists_congr fun _ => eq_comm
    rw [he, he]
    refine ⟨fun h => ?_, fun h => hf h⟩
    have h' := hi h
    change a.symm (a x) ∈ cusps at h'
    rwa [a.symm_apply_apply] at h'
  · intro z w _
    rw [trivial_stab, trivial_stab]

theorem self_normalizing : normalizer (M : Set (Analytic.Aut H)) = M := by
  refine le_antisymm ?_ le_normalizer
  intro a ha
  exact modular_of_cusp_invariance (fun _ hx => maps_cusps ha hx)
    (fun _ hx => maps_cusps (Subgroup.inv_mem _ ha) hx)

theorem refined_orders : Nat.card (Analytic.Aut H) ∈ ({64, 192, 320} : Finset ℕ) := by
  have h := Sylow.card_normalizer_modEq_card (H := M) (p := 2) (n := 6)
    (show Nat.card M = 64 from modular_card)
  rw [self_normalizing, show Nat.card M = 64 from modular_card] at h
  have hc := card_aut_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
  unfold Nat.ModEq at h
  norm_num at h
  omega

end
end Paper60.X0Aut.L96
