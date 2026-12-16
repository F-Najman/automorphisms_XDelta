import CheckTateFaithfulness

/-! # Integral traces from a period quotient

The endomorphism of the period lattice gives the same integral trace
after any Tate realization. For a full lattice its real scalar extension
is precisely the action on the covering space.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace Paper60.OggHecke

open PeriodTate
open scoped TensorProduct

noncomputable section

variable {V A : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup A]

omit [Module ℝ V] in
private theorem periodQuotientEquiv (L : Submodule ℤ V)
    (q : V →+ A) (hq : Function.Surjective q) (hker : ∀ x : V, q x = 0 ↔ x ∈ L) :
    ∃ J : A ≃+ V ⧸ L, ∀ x : V, J (q x) = Submodule.Quotient.mk x := by
  have he : q.toIntLinearMap.ker = L := Submodule.ext hker
  subst L
  exact ⟨(q.toIntLinearMap.quotKerEquivOfSurjective hq).symm.toAddEquiv,
    fun x => q.toIntLinearMap.quotKerEquivOfSurjective_symm_apply hq x⟩

private theorem trace_intertwines {R X Y : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) (f : Module.End R X) (g : Module.End R Y)
    (h : ∀ x, e (f x) = g (e x)) : LinearMap.trace R X f = LinearMap.trace R Y g := by
  have he : e.conj f = g := by
    ext y
    change e (f (e.symm y)) = g y
    rw [h, e.apply_symm_apply]
  rw [← he, LinearMap.trace_conj']

private theorem trace_tate_lattice (L : Submodule ℤ V) [Module.Free ℤ L] [Module.Finite ℤ L]
    (q : V →+ A) (hq : Function.Surjective q) (hker : ∀ x : V, q x = 0 ↔ x ∈ L)
    (u : AddMonoid.End A) (U : V →ₗ[ℝ] V) (hu : ∀ x : V, u (q x) = q (U x))
    (T : Module.End ℤ L) (hT : ∀ x : L, (T x : V) = U x) (p : ℕ) [Fact p.Prime] :
    LinearMap.trace ℤ_[p] (TateModule p A) (TateModule.rep p A (AddMonoid.End A) u) =
      (LinearMap.trace ℤ L T : ℤ_[p]) := by
  classical
  obtain ⟨J, hJ⟩ := periodQuotientEquiv L q hq hker
  have hs : ∀ x ∈ L, U x ∈ L := fun x hx => hT ⟨x, hx⟩ ▸ (T ⟨x, hx⟩).property
  have hU (a : A) : J (u a) = quotEnd ℝ L U hs (J a) := by
    obtain ⟨x, rfl⟩ := hq a
    rw [hu, hJ, hJ, quotEnd_mk]
  let b := Module.Free.chooseBasis ℤ L
  let e := (tateEquivOfInjective (p := p) J.toAddMonoidHom J.injective
    (fun y _ => J.surjective y)).trans (phi2 ℝ p L b).symm
  let f := TateModule.rep p A (AddMonoid.End A) u
  have he (z : TateModule p A) : e (f z) = T.baseChange ℤ_[p] (e z) := by
    apply assemble ℝ p L b U hs T hT J.toAddMonoidHom J.injective
      (fun y _ => J.surjective y) u hU z (f z)
    intro i
    rfl
  rw [trace_intertwines e f _ he, LinearMap.trace_baseChange]
  rfl

private theorem exists_latticeEnd (L : Submodule ℤ V)
    (q : V →+ A) (hker : ∀ x : V, q x = 0 ↔ x ∈ L)
    (u : AddMonoid.End A) (U : V →ₗ[ℝ] V) (hu : ∀ x : V, u (q x) = q (U x)) :
    ∃ T : Module.End ℤ L, ∀ x : L, (T x : V) = U x := by
  have hs (x : L) : U x ∈ L := by
    rw [← hker, ← hu, (hker _).mpr x.property, map_zero]
  exact ⟨LinearMap.codRestrict L ((U.restrictScalars ℤ).comp L.subtype) hs, fun _ => rfl⟩

/-- A lift through a full period quotient has real trace equal to the
same integer as all integral Tate traces. -/
theorem trace_tate_eq_trace_real [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [Module.Free ℤ L] [Module.Finite ℤ L]
    (hspan : Submodule.span ℝ (L : Set V) = ⊤)
    (hrk : Module.finrank ℤ L = Module.finrank ℝ V)
    (q : V →+ A) (hq : Function.Surjective q) (hker : ∀ x : V, q x = 0 ↔ x ∈ L)
    (u : AddMonoid.End A) (U : V →ₗ[ℝ] V) (hu : ∀ x : V, u (q x) = q (U x)) :
    ∃ z : ℤ, LinearMap.trace ℝ V U = (z : ℝ) ∧ ∀ (p : ℕ) [Fact p.Prime],
      LinearMap.trace ℤ_[p] (TateModule p A) (TateModule.rep p A (AddMonoid.End A) u) =
        (z : ℤ_[p]) := by
  obtain ⟨T, hT⟩ := exists_latticeEnd L q hker u U hu
  refine ⟨LinearMap.trace ℤ L T, ?_, trace_tate_lattice L q hq hker u U hu T hT⟩
  have hsurj : Function.Surjective (L.subtype.liftBaseChange ℝ) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange, Submodule.range_subtype]
    exact hspan
  let e := LinearEquiv.ofBijective (L.subtype.liftBaseChange ℝ)
    (OrzechProperty.bijective_of_surjective_of_finrank_le _ hsurj
      (by rw [Module.finrank_baseChange, hrk]))
  have he (z : ℝ ⊗[ℤ] L) : e (T.baseChange ℝ z) = U (e z) := by
    change (L.subtype.liftBaseChange ℝ) (T.baseChange ℝ z) = U (L.subtype.liftBaseChange ℝ z)
    induction z using TensorProduct.inductionOn with
    | tmul a l =>
      rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul,
        map_smul, Submodule.subtype_apply, Submodule.subtype_apply, hT]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← trace_intertwines e _ U he, LinearMap.trace_baseChange]
  rfl

#print axioms trace_tate_eq_trace_real

/-- The compatible division points of an integral basis stay independent,
even if that basis is infinite. -/
theorem linearIndependent_periodTate (L : Submodule ℤ V) {ι : Type} (b : Module.Basis ι ℤ L)
    (p : ℕ) [Fact p.Prime] :
    LinearIndependent ℤ_[p] (fun i => iota ℝ p L (b i)) := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s c hc i hi
  refine (PadicInt.ext_of_toZModPow).1 fun n => ?_
  rw [map_zero, TateModule.toZModPow_eq_appr]
  let l : L := ∑ j ∈ s, (((c j).appr n : ℕ) : ℤ) • b j
  have hn : divLevel ℝ p L n (l : V) = 0 := by
    have hz := congrArg (fun x : TateModule p (V ⧸ L) => (x : ℕ → V ⧸ L) n) hc
    change ((∑ j ∈ s, c j • iota ℝ p L (b j) : TateModule p (V ⧸ L)) : ℕ → V ⧸ L) n =
      ((0 : TateModule p (V ⧸ L)) : ℕ → V ⧸ L) n at hz
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, TateModule.coe_zero, Pi.zero_apply] at hz
    unfold l
    rw [← hz, Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TateModule.smul_apply, coe_iota_apply, Submodule.coe_smul, map_zsmul]
  obtain ⟨μ, hμ⟩ := exists_eq_smul_of_divLevel_eq_zero ℝ p L n l hn
  have hi' : b.repr l i = (((c i).appr n : ℕ) : ℤ) := by
    simp [l, map_sum, Finsupp.finsetSum_apply, hi, Finsupp.single_apply]
  rw [hμ, map_zsmul, Finsupp.smul_apply, smul_eq_mul] at hi'
  have : (((((c i).appr n : ℕ) : ℤ)) : ZMod (p ^ n)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨_, hi'.symm⟩
  rwa [Int.cast_natCast] at this

/-- A free kernel suffices for independence of the Tate trace from the
prime. If the kernel is infinitely generated there is no finite basis on
the Tate side, and Mathlib defines the trace to be zero. -/
theorem HasPeriodLinearLift.trace_tate (L : Submodule ℤ V) [Module.Free ℤ L]
    (q : V →+ A) (hq : Function.Surjective q) (hker : ∀ x : V, q x = 0 ↔ x ∈ L)
    (u : AddMonoid.End A) (hu : HasPeriodLinearLift q u) :
    ∃ z : ℤ, ∀ (p : ℕ) [Fact p.Prime],
      LinearMap.trace ℤ_[p] (TateModule p A) (TateModule.rep p A (AddMonoid.End A) u) =
        (z : ℤ_[p]) := by
  classical
  by_cases hf : Module.Finite ℤ L
  · obtain ⟨U, hU⟩ := hu
    obtain ⟨T, hT⟩ := exists_latticeEnd L q hker u U hU
    exact ⟨_, trace_tate_lattice L q hq hker u U hU T hT⟩
  refine ⟨0, ?_⟩
  intro p hp
  obtain ⟨J, _⟩ := periodQuotientEquiv L q hq hker
  let e := tateEquivOfInjective (p := p) J.toAddMonoidHom J.injective (fun y _ => J.surjective y)
  have hn : ¬ ∃ s : Finset (TateModule p A),
      Nonempty (Module.Basis s ℤ_[p] (TateModule p A)) := by
    rintro ⟨s, ⟨b⟩⟩
    have := Module.Finite.of_basis (b.map e)
    let B := Module.Free.chooseBasis ℤ L
    have := (linearIndependent_periodTate L B p).finite
    exact hf (Module.Finite.of_basis B)
  rw [LinearMap.trace, dite_eq_right hn, LinearMap.zero_apply, Int.cast_zero]

#print axioms linearIndependent_periodTate
#print axioms HasPeriodLinearLift.trace_tate

end
end Paper60.OggHecke
