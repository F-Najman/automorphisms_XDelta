import CheckRealTwistRestriction
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Character

/-! Rank two character comparison in characteristic zero. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

namespace Paper60.Twist
open Paper60.OggPort Representation Polynomial
noncomputable section

variable {k G V W : Type} [Field k] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  (ρ : Representation k G V) (σ : Representation k G W)

omit [FiniteDimensional k V] in
private theorem trace_sq_relation (b : Module.Basis (Fin 2) k V) (T : Module.End k V) :
    (LinearMap.trace k V T)^2 - LinearMap.trace k V (T^2) = 2 * T.det := by
  rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.trace_eq_matrix_trace k b (T^2),
    ← LinearMap.det_toMatrix b, ← LinearMap.toMatrix_pow, pow_two (LinearMap.toMatrix b b T),
    Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem charpoly_of_character_eq [CharZero k]
    (hd : Module.finrank k V = 2) (hd' : Module.finrank k W = 2)
    (he : ρ.character = σ.character) (g : G) : (ρ g).charpoly = (σ g).charpoly := by
  let b := Module.finBasisOfFinrankEq k V hd
  let c := Module.finBasisOfFinrankEq k W hd'
  have ht : ∀ s, LinearMap.trace k V (ρ s) = LinearMap.trace k W (σ s) := congrFun he
  have he' : (ρ g).det = (σ g).det := by
    refine mul_left_cancel₀ (two_ne_zero : (2 : k) ≠ 0) ?_
    rw [← trace_sq_relation b, ← trace_sq_relation c, ← map_pow ρ, ← map_pow σ, ht, ht]
  rw [← LinearMap.charpoly_toMatrix (ρ g) b, ← LinearMap.charpoly_toMatrix (σ g) c,
      Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, LinearMap.det_toMatrix,
      LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace, ← LinearMap.trace_eq_matrix_trace,
      ht, he']

/-- In dimension two, agreement with an irreducible character already
forces an isomorphism, without semisimplicity of the second representation. -/
theorem equiv_of_irreducible [CharZero k] [IsAlgClosed k]
    (hd : Module.finrank k V = 2) (hd' : Module.finrank k W = 2)
    (hi : ρ.IsIrreducible) (he : ρ.character = σ.character) :
    Nonempty (ρ.Equiv σ) := by
  let b := Module.finBasisOfFinrankEq k V hd
  let c := Module.finBasisOfFinrankEq k W hd'
  have hquad (g : G) :
      σ g ^ 2 - LinearMap.trace k V (ρ g) • σ g + LinearMap.det (ρ g) • (1 : Module.End k W) = 0 := by
    have hc := LinearMap.aeval_self_charpoly (σ g)
    rw [← charpoly_of_character_eq ρ σ hd hd' he g, ← LinearMap.charpoly_toMatrix (ρ g) b,
      Matrix.charpoly_fin_two, LinearMap.det_toMatrix, ← LinearMap.trace_eq_matrix_trace] at hc
    simpa only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul] using hc
  -- Apply the purely algebraic case of the multiplicity theorem.
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  obtain ⟨e, he'⟩ := exists_equivariant_copies_of_quadratic_on_dense ρ σ (m := 1)
    (by rwa [mul_one]) b c (continuous_of_discreteTopology) (continuous_of_discreteTopology)
    dense_univ (fun g _ => hquad g)
  let f := e.trans (LinearEquiv.funUnique (Fin 1) k V)
  refine ⟨(Representation.Equiv.mk f fun g => ?_).symm⟩
  exact LinearMap.ext (fun x => he' g x 0)

omit [FiniteDimensional k V] in
private theorem proper_of_reducible (hd : Module.finrank k V = 2) (hi : ¬ρ.IsIrreducible) :
    ∃ U : Subrepresentation ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
  let : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  let : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun he => bot_ne_top (α := Submodule k V) (congrArg Subrepresentation.toSubmodule he)⟩
  by_contra! h
  exact hi ⟨fun U => or_iff_not_imp_left.mpr (h U)⟩

private theorem basis_of_complement
    (hd : Module.finrank k V = 2) {U L : Submodule k V} (hU : U ≠ ⊥) (hU' : U ≠ ⊤)
    (hc : IsCompl U L) :
    ∃ b : Module.Basis (Fin 2) k V, U = Submodule.span k {b 0} ∧ L = Submodule.span k {b 1} := by
  have hL : L ≠ ⊥ := fun h => hU' (by simpa only [h, sup_bot_eq] using hc.sup_eq_top)
  have hL' : L ≠ ⊤ := fun h => hU (by simpa only [h, inf_top_eq] using hc.inf_eq_bot)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  have hi : LinearIndependent k ![x, y] := by
    apply linearIndependent_fin2.mpr
    refine ⟨hy0, fun a ha => ?_⟩
    change a • y = x at ha
    have hm : x ∈ U ⊓ L := ⟨hx, ha ▸ L.smul_mem a hy⟩
    rw [hc.inf_eq_bot] at hm
    exact hx0 hm
  let b := Module.Basis.mk hi (hi.span_eq_top_of_card_eq_finrank (by simp [hd])).ge
  refine ⟨b, ?_, ?_⟩
  · rw [show b 0 = x from Module.Basis.mk_apply _ _ _]
    apply (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) ?_).symm
    rw [finrank_span_singleton hx0]
    have := Submodule.finrank_lt hU'
    omega
  · rw [show b 1 = y from Module.Basis.mk_apply _ _ _]
    apply (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hy) ?_).symm
    rw [finrank_span_singleton hy0]
    have := Submodule.finrank_lt hL'
    omega

omit [FiniteDimensional k V] in
private theorem scalar_on_line {U : Subrepresentation ρ} (x : V)
    (hu : U.toSubmodule = Submodule.span k {x}) (g : G) : ∃ a : k, ρ g x = a • x := by
  have hx : x ∈ U.toSubmodule := by rw [hu]; exact Submodule.mem_span_singleton_self _
  have hx' := U.apply_mem_toSubmodule g hx
  rw [hu, Submodule.mem_span_singleton] at hx'
  exact ⟨_, hx'.choose_spec.symm⟩

private theorem basis_of_semisimple (hd : Module.finrank k V = 2)
    (hi : ¬ρ.IsIrreducible) (hs : ρ.IsSemisimpleRepresentation) :
    ∃ (b : Module.Basis (Fin 2) k V) (χ : Fin 2 → G →* k), ∀ i g, ρ g (b i) = χ i g • b i := by
  obtain ⟨U, hU, hU'⟩ := proper_of_reducible ρ hd hi
  obtain ⟨L,hL⟩ := hs.exists_isCompl U
  have hc : IsCompl U.toSubmodule L.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hL.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hL.sup_eq_top)⟩
  obtain ⟨b,hb,hb'⟩ := basis_of_complement hd
    (fun h => hU (Subrepresentation.toSubmodule_injective h))
    (fun h => hU' (Subrepresentation.toSubmodule_injective h)) hc
  have h (i : Fin 2) (g : G) : ∃ a : k, ρ g (b i) = a • b i := by
    fin_cases i
    · exact scalar_on_line ρ _ hb g
    · exact scalar_on_line ρ _ hb' g
  choose χ hχ using h
  have h1 (i) : χ i 1 = 1 := by
    apply smul_left_injective k (b.ne_zero i)
    dsimp only
    rw [← hχ, map_one, one_apply_eq_self, one_smul]
  have hmul (i) (g t : G) : χ i (g*t) = χ i g * χ i t := by
    apply smul_left_injective k (b.ne_zero i)
    dsimp only
    rw [← hχ, map_mul, mul_apply_eq_comp, hχ, map_smul, hχ, smul_smul, mul_comm]
  exact ⟨b, fun i => ⟨⟨χ i, h1 i⟩, hmul i⟩, hχ⟩

omit [FiniteDimensional k V] in
private theorem char_basis (b : Module.Basis (Fin 2) k V) (χ : Fin 2 → G →* k)
    (hb : ∀ i g, ρ g (b i) = χ i g • b i) (g : G) :
    ρ.character g = χ 0 g + χ 1 g := by
  simp [Representation.character, LinearMap.trace_eq_matrix_trace k b, Matrix.trace_fin_two,
    LinearMap.toMatrix_apply, hb]

private theorem pair_swap [CharZero k] (χ ψ : Fin 2 → G →* k)
    (h : ∀ g, χ 0 g + χ 1 g = ψ 0 g + ψ 1 g) :
    ∃ e : Equiv.Perm (Fin 2), ∀ i g, χ i g = ψ (e i) g := by
  by_cases hh : ∀ g, χ 0 g = ψ 0 g
  · refine ⟨1, fun i g => ?_⟩
    change χ i g = ψ i g
    fin_cases i
    · exact hh g
    · exact add_left_cancel ((h g).trans (congrArg (· + ψ 1 g) (hh g).symm))
  push Not at hh
  obtain ⟨x,hx⟩ := hh
  have hxx := h (x*x)
  simp only [map_mul] at hxx
  have h0 : χ 0 x = ψ 1 x := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (χ 0 x - ψ 0 x) * (χ 0 x - ψ 1 x) = 0 by
      linear_combination hxx / 2 + (χ 0 x - χ 1 x - ψ 0 x - ψ 1 x) / 2 * h x)).resolve_left
    exact sub_ne_zero.mpr hx
  have h1 : χ 1 x = ψ 0 x := by linear_combination h x - h0
  have hflip (g) : χ 0 g = ψ 1 g := by
    have hxg := h (x*g)
    simp only [map_mul, h0, h1] at hxg
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (χ 0 x - ψ 0 x) * (χ 0 g - ψ 1 g) = 0 by
      rw [h0]
      linear_combination hxg - ψ 0 x * h g)).resolve_left
    exact sub_ne_zero.mpr hx
  refine ⟨Equiv.swap 0 1, fun i g => ?_⟩
  fin_cases i
  · simpa using hflip g
  · have : χ 1 g = ψ 0 g := by linear_combination h g - hflip g
    simpa using this

/-- Two semisimple representations of rank two with the same character are equivalent. -/
theorem equiv_of_character_eq [CharZero k] [IsAlgClosed k]
    (hd : Module.finrank k V = 2) (hd' : Module.finrank k W = 2)
    (hρ : ρ.IsSemisimpleRepresentation) (hσ : σ.IsSemisimpleRepresentation)
    (he : ρ.character = σ.character) : Nonempty (ρ.Equiv σ) := by
  by_cases hi : ρ.IsIrreducible
  · exact equiv_of_irreducible ρ σ hd hd' hi he
  by_cases hi' : σ.IsIrreducible
  · exact Nonempty.map (fun e => e.symm) (equiv_of_irreducible σ ρ hd' hd hi' he.symm)
  obtain ⟨b,χ,hb⟩ := basis_of_semisimple ρ hd hi hρ
  obtain ⟨c,ψ,hc⟩ := basis_of_semisimple σ hd' hi' hσ
  obtain ⟨e,he'⟩ := pair_swap χ ψ (fun g => by
    rw [← char_basis ρ b χ hb, ← char_basis σ c ψ hc, he])
  refine ⟨Representation.Equiv.mk (b.equiv c e) fun g => ?_⟩
  apply b.ext
  intro i
  change b.equiv c e (ρ g (b i)) = σ g (b.equiv c e (b i))
  rw [hb, map_smul, Module.Basis.equiv_apply, hc, he']

private theorem semisimple_of_diagonal (hd : Module.finrank k V = 2)
    (b : Module.Basis (Fin 2) k V) (hb : ∀ i g, ∃ a : k, ρ g (b i) = a • b i) :
    ρ.IsSemisimpleRepresentation := by
  constructor
  intro U
  by_cases hu : U = ⊥
  · exact ⟨⊤, hu.symm ▸ isCompl_bot_top⟩
  by_cases hu' : U = ⊤
  · exact ⟨⊥, hu'.symm ▸ isCompl_top_bot⟩
  have hn : U.toSubmodule ≠ ⊥ := fun h => hu (Subrepresentation.toSubmodule_injective h)
  obtain ⟨i,hi⟩ : ∃ i, b i ∉ U.toSubmodule := by
    by_contra! h
    apply hu'
    apply Subrepresentation.toSubmodule_injective
    change U.toSubmodule = ⊤
    rw [← b.span_eq]
    exact le_antisymm (b.span_eq.symm ▸ le_top)
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr h))
  let L : Subrepresentation ρ :=
    ⟨Submodule.span k {b i}, fun g _ hx => by
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨t,ht⟩ := hb i g
      rw [map_smul, ht, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩⟩
  have hp : 0 < Module.finrank k U.toSubmodule := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hn)
  have he : IsCompl U.toSubmodule L.toSubmodule := by
    apply (Submodule.isCompl_iff_disjoint _ _ ?_).mpr
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx.2
      by_cases h : a = 0
      · simpa only [h, zero_smul] using ha.symm
      exfalso
      apply hi
      have hh := U.toSubmodule.smul_mem a⁻¹ hx.1
      rwa [← ha, inv_smul_smul₀ h] at hh
    · change _ ≤ _ + Module.finrank k (Submodule.span k {b i})
      rw [finrank_span_singleton (b.ne_zero i)]
      omega
  exact ⟨L, disjoint_iff.mpr (Subrepresentation.toSubmodule_injective he.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective he.sup_eq_top)⟩

/-- A rank-two representation has a semisimplification on the same vector space.
In a suitable basis it is obtained by retaining the diagonal in the reducible case. -/
theorem semisimplification (hd : Module.finrank k V = 2) :
    ∃ (τ : Representation k G V) (b : Module.Basis (Fin 2) k V),
      τ.IsSemisimpleRepresentation ∧ ρ.character = τ.character ∧
      (∀ g, ρ g = 1 → τ g = 1) ∧
      (τ = ρ ∨ ∀ g, LinearMap.toMatrix b b (τ g) =
        Matrix.diagonal fun i => LinearMap.toMatrix b b (ρ g) i i) := by
  by_cases hi : ρ.IsIrreducible
  · refine ⟨ρ, Module.finBasisOfFinrankEq k V hd, ?_, rfl, fun _ => id, Or.inl rfl⟩
    constructor
    intro U
    rcases hi.eq_bot_or_eq_top U with rfl | rfl
    · exact ⟨⊤, isCompl_bot_top⟩
    · exact ⟨⊥, isCompl_top_bot⟩
  obtain ⟨U,hU,hU'⟩ := proper_of_reducible ρ hd hi
  obtain ⟨L,hL⟩ := exists_isCompl U.toSubmodule
  obtain ⟨b,hb,_⟩ := basis_of_complement hd
    (fun h => hU (Subrepresentation.toSubmodule_injective h))
    (fun h => hU' (Subrepresentation.toSubmodule_injective h)) hL
  let T := LinearMap.toMatrixAlgEquiv b
  let A (g : G) := T (ρ g)
  have hA (g : G) : A g 1 0 = 0 := by
    obtain ⟨a,ha⟩ := scalar_on_line ρ _ hb g
    change LinearMap.toMatrix b b (ρ g) 1 0 = 0
    simp [LinearMap.toMatrix_apply, ha]
  let R : G →* Matrix (Fin 2) (Fin 2) k :=
    { toFun := fun g => Matrix.diagonal fun i => A g i i
      map_one' := by simp [A]
      map_mul' := by
        intro g t
        have h : A (g*t) = A g * A t := by simp only [A, map_mul]
        rw [h, Matrix.diagonal_mul_diagonal]
        apply congrArg Matrix.diagonal
        funext i
        fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hA] }
  let τ : Representation k G V := T.symm.toMonoidHom.comp R
  have hT (g : G) : T (τ g) = R g := T.apply_symm_apply _
  have hτ (g : G) : LinearMap.toMatrix b b (τ g) =
      Matrix.diagonal fun i => LinearMap.toMatrix b b (ρ g) i i := hT g
  refine ⟨τ,b, semisimple_of_diagonal τ hd b ?_, ?_, ?_, Or.inr hτ⟩
  · intro i g
    refine ⟨A g i i, ?_⟩
    apply b.repr.injective
    ext j
    rw [← LinearMap.toMatrix_apply, hτ]
    by_cases h : j = i
    · subst j
      simp [A,T,LinearMap.toMatrixAlgEquiv_apply,LinearMap.toMatrix_apply]
    · simp [h]
  · funext g
    simp [Representation.character, LinearMap.trace_eq_matrix_trace k b, hτ, Matrix.trace_fin_two]
  · intro g hg
    apply T.injective
    rw [hT, map_one]
    change Matrix.diagonal (fun i => T (ρ g) i i) = 1
    simp [hg]

#print axioms equiv_of_irreducible
#print axioms equiv_of_character_eq
#print axioms semisimplification

end
end Paper60.Twist

