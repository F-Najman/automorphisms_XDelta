import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Paper60.Twists

set_option autoImplicit false

/-! A rank-two quadratic self-twist splits into character lines on its kernel. -/

namespace Paper60

open Representation

noncomputable section

/-- A rank-two representation with a nontrivial quadratic self-twist is diagonal on the
kernel of the twist. A representative of the nontrivial coset exchanges the two
eigenlines of the intertwiner, so full-group irreducibility is unnecessary. -/
theorem exists_character_coordinates_of_quadratic_selfTwist
    {k G V : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (hV : Module.finrank k V = 2) (χ : G →* kˣ) (hχ : χ ≠ 1)
    (hquad : ∀ g, χ g ^ 2 = 1) (e : ρ.Equiv (scalarTwist ρ χ)) :
    ∃ (E : V ≃ₗ[k] (Fin 2 → k)) (φ : Fin 2 → χ.ker →* kˣ),
      ∀ (g : χ.ker) (v : V) (i : Fin 2),
        E (ρ g v) i = (φ i g : k) * E v i := by
  classical
  have hd : 0 < Module.finrank k V := by rw [hV]; decide
  let : FiniteDimensional k V := Module.finite_of_finrank_pos hd
  let : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  obtain ⟨s, hs⟩ : ∃ s, χ s ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext h)
  have hsc : (χ s : k) = -1 := by
    have hsq : (χ s : k) ^ 2 = 1 := by simpa [pow_two] using congrArg (fun u : kˣ => (u : k)) (hquad s)
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact (hs (Units.ext h)).elim
    · exact h
  let A : Module.End k V := e.toLinearEquiv.toLinearMap
  have hA (g : G) (v : V) : A (ρ g v) = (χ g : k) • ρ g (A v) := by
    exact IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g v
  obtain ⟨a, ha⟩ := A.exists_eigenvalue
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  obtain ⟨hvA, hv0⟩ := Module.End.hasEigenvector_iff.mp hv
  have hvA' : A v = a • v := Module.End.mem_eigenspace_iff.mp hvA
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_smul] at hvA'
    exact hv0 (e.toLinearEquiv.injective (hvA'.trans A.map_zero.symm))
  let w := ρ s v
  have hw0 : w ≠ 0 := by
    simpa [w] using (ρ.apply_bijective s).injective.ne hv0
  have hwA : A w = (-a) • w := by
    change A (ρ s v) = _
    rw [hA, hsc, hvA', map_smul, smul_smul, neg_one_mul]
  have hne : a ≠ -a := by
    intro h
    apply ha0
    exact (add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp h))
  let u : Fin 2 → V := ![v, w]
  have hu : LinearIndependent k u := by
    rw [linearIndependent_fin2]
    refine ⟨hw0, ?_⟩
    intro c hc
    change c • w = v at hc
    apply hne
    apply smul_left_injective k hv0
    calc
      a • v = A v := hvA'.symm
      _ = A (c • w) := congrArg A hc.symm
      _ = (-a) • (c • w) := by rw [map_smul, hwA, smul_comm]
      _ = (-a) • v := by rw [hc]
  let b := basisOfLinearIndependentOfCardEqFinrank hu (by simp [hV])
  have hb (i : Fin 2) : b i = u i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hu _) i
  let eigenvalue : Fin 2 → k := ![a, -a]
  have hEigenvalue : Function.Injective eigenvalue := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hne h) |
      exact False.elim (hne h.symm)
  have heig (i : Fin 2) : A (b i) = eigenvalue i • b i := by
    rw [hb]
    fin_cases i
    · exact hvA'
    · exact hwA
  have hcoord (i : Fin 2) (x : V) :
      b.coord i (A x) = eigenvalue i * b.coord i x := by
    suffices h : (b.coord i).comp A = eigenvalue i • b.coord i from LinearMap.congr_fun h x
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, heig, map_smul]
    by_cases h : j = i
    · subst j
      simp
    · simp [Ne.symm h]
  let c (i : Fin 2) (g : χ.ker) : k := b.coord i (ρ g (b i))
  have hline (g : χ.ker) (i : Fin 2) : ρ g (b i) = c i g • b i := by
    have hg : χ (g : G) = 1 := g.property
    have hv' : A (ρ g (b i)) = eigenvalue i • ρ g (b i) := by
      rw [hA, hg, Units.val_one, one_smul, heig, map_smul]
    apply b.repr.injective
    ext j
    change b.coord j (ρ g (b i)) = b.coord j (c i g • b i)
    rcases eq_or_ne j i with rfl | hj
    · simp [c]
    · have h := hcoord j (ρ g (b i))
      rw [hv', map_smul, smul_eq_mul] at h
      have hz : b.coord j (ρ g (b i)) = 0 := by
        by_contra hz
        exact hj (hEigenvalue (mul_right_cancel₀ hz h).symm)
      simp [hz, hj]
  have hc0 (i : Fin 2) (g : χ.ker) : c i g ≠ 0 := by
    intro h
    have hn := hline g i
    rw [h, zero_smul] at hn
    exact b.ne_zero i ((ρ.apply_bijective (g : G)).injective (hn.trans (map_zero _).symm))
  let φ (i : Fin 2) : χ.ker →* kˣ :=
    { toFun := fun g ↦ Units.mk0 (c i g) (hc0 i g)
      map_one' := Units.ext (by simp [c])
      map_mul' := fun g h ↦ Units.ext (by
        change c i (g * h) = c i g * c i h
        change b.coord i (ρ ((g : G) * (h : G)) (b i)) = _
        rw [map_mul, mul_apply_eq_comp, hline h i, map_smul, hline g i, smul_smul, map_smul]
        simp [mul_comm]) }
  refine ⟨b.equivFun, φ, fun g v i ↦ ?_⟩
  suffices h : (b.coord i).comp (ρ g) = c i g • b.coord i by
    simpa [φ, Module.Basis.equivFun_apply] using LinearMap.congr_fun h v
  apply b.ext
  intro j
  rw [LinearMap.comp_apply, hline g j, map_smul]
  rcases eq_or_ne i j with rfl | hj
  · rfl
  · simp [hj]

#print axioms exists_character_coordinates_of_quadratic_selfTwist

end
end Paper60
