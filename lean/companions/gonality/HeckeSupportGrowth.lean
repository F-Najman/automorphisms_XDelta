import HeckeIteration
import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum

/-! Support growth and the cusp criterion with no finiteness hypothesis on the conjugates. -/

namespace Paper60.GonalityBridge

open TauCeti.AlgebraicGeometry
open Function

noncomputable section

variable {X : Type*}

theorem monotone_of_effective_point_images (T : WeilDivisor X →+ WeilDivisor X)
    (heff : ∀ P, 0 ≤ T (WeilDivisor.ofPoint P)) : Monotone T := by
  have hnonneg (D : WeilDivisor X) (hD : 0 ≤ D) : 0 ≤ T D := by
    nth_rw 1 [WeilDivisor.eq_sum_coeff_smul_ofPoint D]
    simp only [map_sum, map_zsmul]
    exact Finset.sum_nonneg fun P _ => zsmul_nonneg (heff P) (WeilDivisor.coeff_nonneg hD P)
  intro D E hDE
  have h := hnonneg (E - D) (sub_nonneg.mpr hDE)
  rwa [map_sub, sub_nonneg] at h

/-- An effective divisor contains the point divisor of each point of its support. -/
theorem pointDivisor_le_of_mem_support {D : WeilDivisor X} (hD : 0 ≤ D)
    {P : X} (hP : P ∈ D.support) : WeilDivisor.ofPoint P ≤ D := by
  intro Q
  change (WeilDivisor.ofPoint P).coeff Q ≤ D.coeff Q
  by_cases h : Q = P
  · subst Q
    have hpos := WeilDivisor.coeff_nonneg hD P
    have hne := WeilDivisor.mem_support_iff.mp hP
    rw [WeilDivisor.coeff_ofPoint_self]
    omega
  · rw [WeilDivisor.coeff_ofPoint_of_ne h]
    exact WeilDivisor.coeff_nonneg hD Q

private theorem iterate_nonneg (T : WeilDivisor X →+ WeilDivisor X)
    (hT : Monotone T) {D : WeilDivisor X} (hD : 0 ≤ D) (n : ℕ) :
    0 ≤ (T^[n]) D := by
  induction n with
  | zero => exact hD
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simpa only [map_zero] using hT ih

/-- Two support paths can be concatenated for an effective divisor correspondence. -/
theorem mem_support_iterate_add (T : WeilDivisor X →+ WeilDivisor X)
    (heff : ∀ P, 0 ≤ T (WeilDivisor.ofPoint P))
    {P Q R : X} {m n : ℕ}
    (hPQ : Q ∈ ((T^[m]) (WeilDivisor.ofPoint P)).support)
    (hQR : R ∈ ((T^[n]) (WeilDivisor.ofPoint Q)).support) :
    R ∈ ((T^[m + n]) (WeilDivisor.ofPoint P)).support := by
  have hT := monotone_of_effective_point_images T heff
  have hQ := pointDivisor_le_of_mem_support
    (iterate_nonneg T hT (WeilDivisor.ofPoint_nonneg P) m) hPQ
  rw [Nat.add_comm, Function.iterate_add_apply]
  have hle := (hT.iterate n) hQ
  rw [WeilDivisor.mem_support_iff] at hQR ⊢
  have hnonneg := WeilDivisor.coeff_nonneg
    (iterate_nonneg T hT (WeilDivisor.ofPoint_nonneg Q) n) R
  exact (lt_of_lt_of_le (lt_of_le_of_ne hnonneg hQR.symm)
    (hle R)).ne'

private theorem finite_iUnion_of_monotone_card_le {F : ℕ → Finset X} (hF : Monotone F)
    {B : ℕ} (hB : ∀ n, (F n).card ≤ B) :
    (⋃ n : ℕ, (↑(F n) : Set X)).Finite := by
  classical
  have hrange : (Set.range fun n => (F n).card).Finite :=
    (Set.finite_Iic B).subset (by rintro _ ⟨n, rfl⟩; exact hB n)
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image hrange.toFinset id
    (by simpa only [Set.Finite.toFinset_nonempty] using Set.range_nonempty (fun n => (F n).card))
  obtain ⟨k, rfl⟩ := hrange.mem_toFinset.mp hb
  refine (F k).finite_toSet.subset ?_
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  have hsub : F k ⊆ F (max k n) := hF (le_max_left k n)
  have hc : (F (max k n)).card ≤ (F k).card :=
    hmax _ (hrange.mem_toFinset.mpr ⟨max k n, rfl⟩)
  have heq : F k = F (max k n) := Finset.eq_of_subset_of_card_le hsub hc
  change x ∈ F k
  rw [heq]
  exact hF (le_max_right k n) hn

/-- A return of positive length at the starting point forces support sizes to be unbounded
whenever the union of the supports is infinite. The supports are nested on each residue class
of the return length. -/
theorem exists_lt_support_card_of_infinite_forwardDivisorOrbit
    (T : WeilDivisor X →+ WeilDivisor X)
    (heff : ∀ P, 0 ≤ T (WeilDivisor.ofPoint P))
    {P : X} {L : ℕ} (hL : 0 < L)
    (hreturn : P ∈ ((T^[L]) (WeilDivisor.ofPoint P)).support)
    (hinfinite : (forwardDivisorOrbit T P).Infinite) (B : ℕ) :
    ∃ n, B < ((T^[n]) (WeilDivisor.ofPoint P)).support.card := by
  by_contra! hB
  have hstep (n : ℕ) : ((T^[n]) (WeilDivisor.ofPoint P)).support ⊆
      ((T^[L + n]) (WeilDivisor.ofPoint P)).support :=
    fun _ h => mem_support_iterate_add T heff hreturn h
  let F (r : Fin L) (n : ℕ) := ((T^[r.val + L * n]) (WeilDivisor.ofPoint P)).support
  have hfinite (r : Fin L) : (⋃ n : ℕ, (↑(F r n) : Set X)).Finite := by
    refine finite_iUnion_of_monotone_card_le (monotone_nat_of_le_succ ?_) (fun n => hB _)
    intro n
    change ((T^[r.val + L * n]) (WeilDivisor.ofPoint P)).support ⊆
      ((T^[r.val + L * (n + 1)]) (WeilDivisor.ofPoint P)).support
    have heq : r.val + L * (n + 1) = L + (r.val + L * n) := by
      rw [Nat.mul_succ]
      omega
    rw [heq]
    exact hstep _
  apply hinfinite
  refine (Set.finite_iUnion hfinite).subset ?_
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨⟨n % L, Nat.mod_lt n hL⟩, Set.mem_iUnion.mpr ⟨n / L, ?_⟩⟩
  change x ∈ ((T^[n % L + L * (n / L)]) (WeilDivisor.ofPoint P)).support
  rwa [Nat.mod_add_div]

/-- The twisted correspondence preserves a finite forward-closed locus if every exterior point
has a positive return and an infinite forward orbit. No finiteness of the conjugates is needed. -/
theorem mapsTo_of_return_of_infinite_forwardDivisorOrbit
    (T : WeilDivisor X →+ WeilDivisor X)
    (heff : ∀ P, 0 ≤ T (WeilDivisor.ofPoint P))
    (σ u : Equiv.Perm X)
    (hσ : ∀ P, T (WeilDivisor.ofPoint (σ P)) = WeilDivisor.pushforward σ (T (WeilDivisor.ofPoint P)))
    (hu : ∀ P, T (WeilDivisor.ofPoint (u P)) =
      WeilDivisor.pushforward (conjugateIterate σ u 1) (T (WeilDivisor.ofPoint P)))
    {S : Set X} (hS : S.Finite)
    (hclosed : ∀ P ∈ S, (↑(T (WeilDivisor.ofPoint P)).support : Set X) ⊆ S)
    (hreturn : ∀ P ∉ S, ∃ L > 0, P ∈ ((T^[L]) (WeilDivisor.ofPoint P)).support)
    (hinfinite : ∀ P ∉ S, (forwardDivisorOrbit T P).Infinite) :
    Set.MapsTo u S S := by
  classical
  intro P hP
  by_contra hn
  have hiter (n : ℕ) : (↑((T^[n]) (WeilDivisor.ofPoint P)).support : Set X) ⊆ S := by
    induction n with
    | zero => simpa [WeilDivisor.support_ofPoint] using hP
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact support_subset_of_forwardClosed T S hclosed ih
  obtain ⟨L, hL, hret⟩ := hreturn (u P) hn
  obtain ⟨n, hnlarge⟩ := exists_lt_support_card_of_infinite_forwardDivisorOrbit T heff hL hret
    (hinfinite (u P) hn) hS.toFinset.card
  have hbound : ((T^[n]) (WeilDivisor.ofPoint P)).support.card ≤ hS.toFinset.card :=
    Finset.card_le_card fun _ h => hS.mem_toFinset.mpr (hiter n h)
  rw [← WeilDivisor.pushforward_ofPoint u,
    iterate_correspondence_identity T σ u hσ hu, WeilDivisor.pushforward_apply] at hnlarge
  exact (not_lt_of_ge ((Finset.card_le_card Finsupp.mapDomain_support).trans
    (Finset.card_image_le.trans hbound))) hnlarge

#print axioms mem_support_iterate_add
#print axioms exists_lt_support_card_of_infinite_forwardDivisorOrbit
#print axioms mapsTo_of_return_of_infinite_forwardDivisorOrbit

end

end Paper60.GonalityBridge
