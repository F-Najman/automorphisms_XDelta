import Check69Pencil

/-! A group argument for the degree-four map with parameter t.

Only normalizer elements whose square fixes t are needed. Neither the full
automorphism group nor the sign-change subgroup needs to be identified
with a group of matrices in this argument.
-/

namespace Paper60.OpusBases.X69.Pencil

variable {G : Type*} [Group G]

theorem normalizer_step [Finite G] (W : Subgroup G) (hp : IsPGroup 2 G) (hw : W ≠ ⊤) :
    ∃ g ∈ Subgroup.normalizer (W : Set G), g ∉ W ∧ g^2 ∈ W := by
  have : Group.IsNilpotent G := hp.isNilpotent
  obtain ⟨g, hg, hnot⟩ := IsConcreteLE.exists_of_lt
    (Group.normalizerCondition_of_isNilpotent W (lt_top_iff_ne_top.mpr hw))
  obtain ⟨k, hk⟩ := hp g
  suffices ∀ n : ℕ, g^(2^n) ∈ W →
      ∃ s ∈ Subgroup.normalizer (W : Set G), s ∉ W ∧ s^2 ∈ W by
    apply this k
    rw [hk]
    exact W.one_mem
  intro n
  induction n with
  | zero => simp [hnot]
  | succ n ih =>
    rw [pow_succ, pow_mul]
    intro hn
    by_cases hm : g^(2^n) ∈ W
    · exact ih hm
    · exact ⟨_, Subgroup.pow_mem _ hg (2^n), hm, hn⟩

end Paper60.OpusBases.X69.Pencil

#print axioms Paper60.OpusBases.X69.Pencil.normalizer_step
