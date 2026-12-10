import GonalityDivisorUniqueness
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Place

/-! The gonality argument in Proposition 4.1(c), for divisors on a compact complex curve. -/

namespace Paper60.GonalityBridge

open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- Two effective analytic divisors of degree below gonality coincide if they are linearly
equivalent. Points and their orders are identified with the places of the meromorphic field. -/
theorem analytic_effective_eq_of_linearlyEquivalent_of_degree_lt_gonality
    {D E : WeilDivisor X} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hdeg : WeilDivisor.degree D < gonality ℂ (MeromorphicFunction X))
    (hlin : (MeromorphicFunction.orderSystem X).LinearlyEquivalent D E) : D = E := by
  let e := MeromorphicFunction.placeEquiv (X := X)
  let F := MeromorphicFunction X
  let hF : IsFunctionField ℂ F := MeromorphicFunction.isFunctionField
  let t : WeilDivisor X →+ Divisor ℂ F := WeilDivisor.pushforward e
  have coeff_t (A : WeilDivisor X) (x : X) : (t A).coeff (e x) = A.coeff x := by
    rw [← WeilDivisor.coeff_pullback e.injective, WeilDivisor.pullback_pushforward]
  have degree_t (A : WeilDivisor X) : Divisor.degree (t A) = WeilDivisor.degree A := by
    rw [Divisor.degree_eq_weightedDegree, WeilDivisor.weightedDegree_pushforward]
    have hw : (fun P : Place ℂ F => (P.degree : ℤ)) ∘ e = fun _ => 1 := by
      funext x
      change ((MeromorphicFunction.place x).degree : ℤ) = 1
      simp only [MeromorphicFunction.degree_place, Nat.cast_one]
    rw [hw, WeilDivisor.weightedDegree_one_eq_degree]
  have ht : Function.Injective t := by
    intro A B heq
    ext x
    rw [← coeff_t, heq, coeff_t]
  apply ht
  apply GonalityDensity.effective_eq_of_linearlyEquivalent_of_degree_lt_gonality hF
    (WeilDivisor.pushforward_nonneg hD e) (WeilDivisor.pushforward_nonneg hE e)
    (by rwa [degree_t])
  obtain ⟨u, hu⟩ :=
    ((MeromorphicFunction.orderSystem X).linearlyEquivalent_iff_exists_principalDivisor).mp hlin
  apply (Divisor.linearlyEquivalent_iff hF).mpr
  refine ⟨u.toMul, ?_⟩
  rw [← map_sub, ← hu]
  ext P
  obtain ⟨x, rfl⟩ := e.surjective P
  change (Divisor.principal hF u.toMul).coeff (e x) =
    (t ((MeromorphicFunction.orderSystem X).principalDivisor u)).coeff (e x)
  rw [Divisor.coeff_principal, coeff_t]
  apply WithTop.coe_injective
  exact (MeromorphicFunction.coe_ord_place x (Units.ne_zero _)).trans
    (MeromorphicFunction.coe_coeff_principalDivisor_orderSystem u x).symm

/-- Agreement on the classes of point differences, finite reverse supports of the first
correspondence, and gonality greater than twice the common degree force pointwise equality. -/
theorem correspondence_eq_of_divisorClass_eq_of_two_mul_lt_gonality
    (C₁ C₂ : X → WeilDivisor X) (d : ℕ)
    (heff₁ : ∀ P, 0 ≤ C₁ P) (heff₂ : ∀ P, 0 ≤ C₂ P)
    (hdeg₁ : ∀ P, WeilDivisor.degree (C₁ P) = d)
    (hdeg₂ : ∀ P, WeilDivisor.degree (C₂ P) = d)
    (hfinite : ∀ x, {Q : X | x ∈ (C₁ Q).support}.Finite)
    (hclass : ∀ P Q, (MeromorphicFunction.orderSystem X).divisorClass (C₁ P - C₁ Q) =
      (MeromorphicFunction.orderSystem X).divisorClass (C₂ P - C₂ Q))
    (hgon : 2 * d < gonality ℂ (MeromorphicFunction X)) : C₁ = C₂ := by
  classical
  funext P
  have : Infinite X := by
    let := Module.punctured_nhds_neBot ℝ ℂ (chartAt ℂ P P)
    apply not_finite_iff_infinite.mp
    intro hfin
    have htarget := infinite_of_mem_nhds (chartAt ℂ P P) (chart_target_mem_nhds ℂ P)
    apply htarget
    rw [← (chartAt ℂ P).image_source_eq_target]
    exact (Set.toFinite _).image _
  have hbad : (⋃ x ∈ (↑(C₁ P).support : Set X), {Q : X | x ∈ (C₁ Q).support}).Finite :=
    (C₁ P).support.finite_toSet.biUnion fun x _ ↦ hfinite x
  obtain ⟨Q, hQ⟩ := hbad.exists_notMem
  let cl := (MeromorphicFunction.orderSystem X).divisorClass
  have hlin : (MeromorphicFunction.orderSystem X).LinearlyEquivalent
      (C₁ P + C₂ Q) (C₂ P + C₁ Q) := by
    apply (MeromorphicFunction.orderSystem X).divisorClass_eq_iff.mp
    change cl (C₁ P + C₂ Q) = cl (C₂ P + C₁ Q)
    have h := hclass P Q
    change cl (C₁ P - C₁ Q) = cl (C₂ P - C₂ Q) at h
    rw [map_sub, map_sub] at h
    simpa only [map_add, add_comm (cl (C₁ Q)) (cl (C₂ P))] using
      (sub_eq_sub_iff_add_eq_add.mp h)
  have heq : C₁ P + C₂ Q = C₂ P + C₁ Q :=
    analytic_effective_eq_of_linearlyEquivalent_of_degree_lt_gonality
      (add_nonneg (heff₁ P) (heff₂ Q)) (add_nonneg (heff₂ P) (heff₁ Q))
      (by rw [WeilDivisor.degree_add, hdeg₁, hdeg₂, ← two_mul]; exact_mod_cast hgon) hlin
  have hle : C₁ P ≤ C₂ P := by
    intro x
    by_cases hx : x ∈ (C₁ P).support
    · have hnot : x ∉ (C₁ Q).support := fun hxQ =>
        hQ (Set.mem_iUnion₂.mpr ⟨x, hx, hxQ⟩)
      have hz := Finsupp.notMem_support_iff.mp hnot
      have h := congrArg (fun A : WeilDivisor X => A.coeff x) heq
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_add] at h
      change (C₁ Q).coeff x = 0 at hz
      have h₂ : 0 ≤ (C₂ Q).coeff x := WeilDivisor.coeff_le_coeff (heff₂ Q) x
      change (C₁ P).coeff x ≤ (C₂ P).coeff x
      omega
    · rw [Finsupp.notMem_support_iff.mp hx]
      exact heff₂ P x
  exact (sub_eq_zero.mp (WeilDivisor.eq_zero_of_degree_eq_zero (sub_nonneg.mpr hle)
    (by rw [WeilDivisor.degree_sub, hdeg₁, hdeg₂, sub_self]))).symm

/-- The same criterion expressed using endomorphisms of TauCeti's degree-zero divisor class
group. The action hypotheses identify the image of the class of each point difference. -/
theorem correspondence_eq_of_picZero_endomorphisms_eq
    (C₁ C₂ : X → WeilDivisor X) (d : ℕ)
    (heff₁ : ∀ P, 0 ≤ C₁ P) (heff₂ : ∀ P, 0 ≤ C₂ P)
    (hdeg₁ : ∀ P, WeilDivisor.degree (C₁ P) = d)
    (hdeg₂ : ∀ P, WeilDivisor.degree (C₂ P) = d)
    (hfinite : ∀ x, {Q : X | x ∈ (C₁ Q).support}.Finite)
    (hgon : 2 * d < gonality ℂ (MeromorphicFunction X)) :
    let S := MeromorphicFunction.orderSystem X
    let hS : S.IsWeightedDegreeZero (fun _ => 1) :=
      MeromorphicFunction.orderSystem_isUnweightedDegreeZero (X := X)
    let Pic := S.picZero (fun _ => 1) hS
    let pointClass (P Q : X) : Pic :=
      ⟨S.divisorClass (WeilDivisor.pointDifference P Q), by
        dsimp only [Pic]
        rw [S.divisorClass_mem_picZero, WeilDivisor.weightedDegree_one_eq_degree,
          WeilDivisor.degree_pointDifference]⟩
    ∀ (f₁ f₂ : Pic →+ Pic), f₁ = f₂ →
      (∀ P Q, (f₁ (pointClass P Q) : S.ClassGroup) = S.divisorClass (C₁ P - C₁ Q)) →
      (∀ P Q, (f₂ (pointClass P Q) : S.ClassGroup) = S.divisorClass (C₂ P - C₂ Q)) →
      C₁ = C₂ := by
  intro S hS Pic pointClass f₁ f₂ hEq h₁ h₂
  subst f₂
  exact correspondence_eq_of_divisorClass_eq_of_two_mul_lt_gonality C₁ C₂ d
    heff₁ heff₂ hdeg₁ hdeg₂ hfinite (fun P Q => (h₁ P Q).symm.trans (h₂ P Q)) hgon

/-- The rigidity criterion applied to precomposition and pushforward by bijections of points.
In particular both bijections can be the underlying equivalences of biholomorphisms. -/
theorem twisted_correspondence_eq_of_divisorClass_eq
    (H : X → WeilDivisor X) (u v : X ≃ X) (d : ℕ)
    (heff : ∀ P, 0 ≤ H P) (hdeg : ∀ P, WeilDivisor.degree (H P) = d)
    (hfinite : ∀ x, {Q : X | x ∈ (H Q).support}.Finite)
    (hclass : ∀ P Q, (MeromorphicFunction.orderSystem X).divisorClass (H (u P) - H (u Q)) =
      (MeromorphicFunction.orderSystem X).divisorClass (WeilDivisor.pushforward v (H P - H Q)))
    (hgon : 2 * d < gonality ℂ (MeromorphicFunction X)) :
    ∀ P, H (u P) = WeilDivisor.pushforward v (H P) := by
  apply congrFun
  apply correspondence_eq_of_divisorClass_eq_of_two_mul_lt_gonality
    (fun P => H (u P)) (fun P => WeilDivisor.pushforward v (H P)) d
  · exact fun P => heff (u P)
  · exact fun P => WeilDivisor.pushforward_nonneg (heff P) v
  · exact fun P => hdeg (u P)
  · intro P
    rw [WeilDivisor.degree_pushforward, hdeg]
  · intro x
    exact (hfinite x).preimage u.injective.injOn
  · intro P Q
    simpa only [map_sub] using hclass P Q
  · exact hgon

#print axioms analytic_effective_eq_of_linearlyEquivalent_of_degree_lt_gonality
#print axioms correspondence_eq_of_divisorClass_eq_of_two_mul_lt_gonality
#print axioms correspondence_eq_of_picZero_endomorphisms_eq
#print axioms twisted_correspondence_eq_of_divisorClass_eq

end Paper60.GonalityBridge
