import FibreIsoEquiv
import FibreExcForget

/-!
# Forgetting from `H` to `H'` on isomorphism classes of marked pairs

Scratch work for Paper 60, §2 (Claude Opus 5.5, 22 December 2026); the intrinsic form of queue
item U2.

For `H ≤ H'`, `forgetClass : IsoClass M H a → IsoClass M H' a`, `[(E, ±H·Q)] ↦ [(E, ±H'·Q)]`, is
well defined, and **`fibres_forget`**: the bijections between places over `j = a` and isomorphism
classes of marked pairs can be chosen at levels `H` and `H'` so that restriction of places
`F_H ⊇ F_{H'}` corresponds to `forgetClass`, at every finite `a`. For `H' = ±(ℤ/M)ˣ` this is the
map to `X₀(M)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open ModularCurve AlgebraicCurve WeierstrassCurve WeierstrassCurve.Affine Paper60.OggPort
  SemilinearAut

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_natural_diamond_algHom_qExpFunctionFieldC_gammaH_of_transcendental_j.P2MKcDICTH
  (orb XH orb_eq_of_mem mem_orb_self nsmul_of_addOrderOf_eq image_orb)

local notation "ℚbar" => AlgebraicClosure ℚ

variable (M : ℕ) [NeZero M]

section Forget

variable {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H')

open scoped Classical in
/-- `±H·Q ↦ ±H'·Q`. -/
def forgetMarking {A : Type*} [AddCommGroup A] (s : XH A M H) : XH A M H' :=
  ⟨orb H' s.2.choose, s.2.choose, s.2.choose_spec.1, rfl⟩

include hHH' in
theorem forgetMarking_val {A : Type*} [AddCommGroup A] (s : XH A M H) {Q : A}
    (hQ : addOrderOf Q = M) (hs : s.1 = orb H Q) : (forgetMarking M (H' := H') s).1 = orb H' Q := by
  obtain ⟨hQ₀, hsQ₀⟩ := s.2.choose_spec
  set Q₀ := s.2.choose with hQ₀def
  have hmem : Q₀ ∈ orb H Q := by
    have h1 : Q₀ ∈ s.1 := by
      rw [hsQ₀]
      exact mem_orb_self H (nsmul_of_addOrderOf_eq hQ₀)
    rwa [hs] at h1
  show orb H' Q₀ = orb H' Q
  exact orb_eq_of_mem H' (nsmul_of_addOrderOf_eq hQ) (mem_orb_mono M hHH' hmem)

include hHH' in
theorem markingMapE_forgetMarking {A B : Type*} [AddCommGroup A] [AddCommGroup B] (T : A ≃+ B)
    (s : XH A M H) :
    markingMapE H' T (forgetMarking M (H' := H') s) = forgetMarking M (H' := H') (markingMapE H T s) := by
  obtain ⟨hQ, hsQ⟩ := s.2.choose_spec
  set Q := s.2.choose with hQdef
  have hTQ : addOrderOf (T Q) = M := by rw [AddEquiv.addOrderOf_eq, hQ]
  have himg : ∀ (K : Subgroup (ZMod M)ˣ) R, T '' orb K R = orb K (T R) := fun K R =>
    image_orb K T.toAddMonoidHom R
  apply Subtype.ext
  rw [markingMapE_val, forgetMarking_val M hHH' (markingMapE H T s) hTQ
    (by rw [markingMapE_val, hsQ, himg])]
  show T '' orb H' Q = orb H' (T Q)
  exact himg H' Q

open scoped Classical in
/-- Forgetting on marked pairs. -/
def forgetPair {a : ℚbar} (p : MarkedPair M H a) : MarkedPair M H' a :=
  ⟨p.E, p.hj, forgetMarking M p.s⟩

include hHH' in
theorem forgetPair_iso {a : ℚbar} {p q : MarkedPair M H a} (h : PairIso M H p q) :
    PairIso M H' (forgetPair M p) (forgetPair M q) := by
  obtain ⟨C, hC, T, hT, hs⟩ := h
  exact ⟨C, hC, T, hT, by
    show markingMapE H' T (forgetMarking M p.s) = forgetMarking M q.s
    rw [markingMapE_forgetMarking M hHH', hs]⟩

/-- Forgetting on isomorphism classes. -/
def forgetClass {a : ℚbar} : IsoClass M H a → IsoClass M H' a :=
  Quotient.map (forgetPair M) (fun _ _ h => forgetPair_iso M hHH' h)

end Forget

variable {M} (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)

open scoped Classical in
/-- From a model-level forgetful law modulo `G'` to the class-level law. -/
theorem psiOf_forget {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H') {a : ℚbar}
    (E₀ : WeierstrassCurve ℚbar) [E₀.IsElliptic] (hE₀ : E₀.j = a)
    (G' : Set (E₀.toAffine.Point ≃+ E₀.toAffine.Point))
    (π : PlaceOver M H a → XH E₀.toAffine.Point M H)
    (π' : PlaceOver M H' a → XH E₀.toAffine.Point M H')
    (hiso' : ∀ s s' : XH E₀.toAffine.Point M H',
      PairIso M H' (⟨E₀, hE₀, s⟩ : MarkedPair M H' a) ⟨E₀, hE₀, s'⟩ ↔
        ∃ γ ∈ G', s' = markingMap H' γ s)
    (v : PlaceOver M H a) (v' : PlaceOver M H' a) (Q : E₀.toAffine.Point) (hQ : addOrderOf Q = M)
    (hvQ : (π v).1 = orb H Q) (γ : E₀.toAffine.Point ≃+ E₀.toAffine.Point) (hγ : γ ∈ G')
    (hv' : (π' v').1 = orb H' (γ Q)) :
    psiOf M H' E₀ hE₀ π' v' = forgetClass M hHH' (psiOf M H E₀ hE₀ π v) := by
  refine Quotient.sound ((pairIso_equivalence M H' a).symm ((hiso' _ _).2 ⟨γ, hγ, ?_⟩))
  apply Subtype.ext
  rw [hv', markingMap_val]
  show orb H' (γ Q) = γ '' (forgetMarking M (H' := H') (π v)).1
  rw [forgetMarking_val M hHH' (π v) hQ hvQ]
  exact (image_orb H' γ.toAddMonoidHom Q).symm

open scoped Classical in
include κ in
/-- **Forgetful compatibility of the classification by isomorphism classes of marked pairs.** -/
theorem fibres_forget (hM2 : 2 ≤ M) {H H' : Subgroup (ZMod M)ˣ} (hHH' : H ≤ H') :
    (∃ (Ψ : ∀ a : ℚbar, a ≠ 0 → a ≠ 1728 → PlaceOver M H a → IsoClass M H a)
        (Ψ' : ∀ a : ℚbar, a ≠ 0 → a ≠ 1728 → PlaceOver M H' a → IsoClass M H' a),
      (∀ a ha0 ha1, Function.Bijective (Ψ a ha0 ha1)) ∧
      (∀ a ha0 ha1, Function.Bijective (Ψ' a ha0 ha1)) ∧
      ∀ a ha0 ha1 (v : PlaceOver M H a)
        (hv' : IsOver M H' a (v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH'))),
        Ψ' a ha0 ha1 ⟨_, hv'⟩ = forgetClass M hHH' (Ψ a ha0 ha1 v)) ∧
    (∃ (Ψ : PlaceOver M H 1728 → IsoClass M H 1728) (Ψ' : PlaceOver M H' 1728 → IsoClass M H' 1728),
      Function.Bijective Ψ ∧ Function.Bijective Ψ' ∧
      ∀ (v : PlaceOver M H 1728)
        (hv' : IsOver M H' 1728 (v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH'))),
        Ψ' ⟨_, hv'⟩ = forgetClass M hHH' (Ψ v)) ∧
    (∃ (Ψ : PlaceOver M H 0 → IsoClass M H 0) (Ψ' : PlaceOver M H' 0 → IsoClass M H' 0),
      Function.Bijective Ψ ∧ Function.Bijective Ψ' ∧
      ∀ (v : PlaceOver M H 0)
        (hv' : IsOver M H' 0 (v.1.restrictAlong (forgetBar M hHH') (forgetBar_isIntegral M κ hM2 hHH'))),
        Ψ' ⟨_, hv'⟩ = forgetClass M hHH' (Ψ v)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Ordinary fibres: any fibre maps with `Specializes`.
    have hH := fun a (ha0 : a ≠ 0) (ha1 : a ≠ 1728) => finite_fibre_spec M H κ hM2 ha0 ha1
    have hH' := fun a (ha0 : a ≠ 0) (ha1 : a ≠ 1728) => finite_fibre_spec M H' κ hM2 ha0 ha1
    choose π hπ hrat using hH
    choose π' hπ' hrat' using hH'
    refine ⟨fun a ha0 ha1 => psiOf M H _ (fibreCurve_baseChange_j a) (π a ha0 ha1),
      fun a ha0 ha1 => psiOf M H' _ (fibreCurve_baseChange_j a) (π' a ha0 ha1),
      fun a ha0 ha1 => ?_, fun a ha0 ha1 => ?_, fun a ha0 ha1 v hv' => ?_⟩
    · obtain ⟨hp, hiso⟩ := classify_ordinary M H ha0 ha1
      refine psiOf_bijective M H _ _ {AddEquiv.refl _} _ ?_ ?_ hp hiso
      · rintro v v' ⟨γ, hγ, h⟩
        rw [Set.mem_singleton_iff.1 hγ, markingMap_refl'] at h
        exact (π a ha0 ha1).injective h.symm
      · intro s
        exact ⟨(π a ha0 ha1).symm s, AddEquiv.refl _, rfl, by
          rw [markingMap_refl', Equiv.apply_symm_apply]⟩
    · obtain ⟨hp, hiso⟩ := classify_ordinary M H' ha0 ha1
      refine psiOf_bijective M H' _ _ {AddEquiv.refl _} _ ?_ ?_ hp hiso
      · rintro v v' ⟨γ, hγ, h⟩
        rw [Set.mem_singleton_iff.1 hγ, markingMap_refl'] at h
        exact (π' a ha0 ha1).injective h.symm
      · intro s
        exact ⟨(π' a ha0 ha1).symm s, AddEquiv.refl _, rfl, by
          rw [markingMap_refl', Equiv.apply_symm_apply]⟩
    · obtain ⟨hQ, hsQ⟩ := (π a ha0 ha1 v).2.choose_spec
      obtain ⟨hv'', hfor⟩ := forget_fibre_map M κ hM2 hHH' ha0 ha1 (π a ha0 ha1)
        (π' a ha0 ha1) (hπ a ha0 ha1) (hπ' a ha0 ha1) v _ hQ hsQ
      obtain ⟨-, hiso'⟩ := classify_ordinary M H' ha0 ha1
      exact psiOf_forget hHH' _ _ _ _ _ hiso' v ⟨_, hv'⟩ _ hQ hsQ (AddEquiv.refl _) rfl hfor
  · obtain ⟨β, β', π, π', h, h', hfor⟩ := (forget_exceptional M κ hM2 hHH').1
    obtain ⟨hβ, -, hinj, hsurj, -, -⟩ := h
    obtain ⟨hβ', -, hinj', hsurj', -, -⟩ := h'
    obtain ⟨hp, hiso⟩ := classify_1728 M H β hβ
    obtain ⟨hp', hiso'⟩ := classify_1728 M H' β' hβ'
    refine ⟨psiOf M H _ Eex1728_j π, psiOf M H' _ Eex1728_j π', ?_, ?_, fun v hv' => ?_⟩
    · refine psiOf_bijective M H _ _ {AddEquiv.refl _, β} π ?_ ?_ hp hiso
      · rintro v v' ⟨γ, hγ, hvv⟩
        apply hinj
        rcases hγ with rfl | rfl
        · left; rw [hvv, markingMap_refl']
        · exact Or.inr hvv
      · intro s
        obtain ⟨v, hv | hv⟩ := hsurj s
        · exact ⟨v, AddEquiv.refl _, Or.inl rfl, by rw [hv, markingMap_refl']⟩
        · exact ⟨v, β, Or.inr rfl, hv⟩
    · refine psiOf_bijective M H' _ _ {AddEquiv.refl _, β'} π' ?_ ?_ hp' hiso'
      · rintro v v' ⟨γ, hγ, hvv⟩
        apply hinj'
        rcases hγ with rfl | rfl
        · left; rw [hvv, markingMap_refl']
        · exact Or.inr hvv
      · intro s
        obtain ⟨v, hv | hv⟩ := hsurj' s
        · exact ⟨v, AddEquiv.refl _, Or.inl rfl, by rw [hv, markingMap_refl']⟩
        · exact ⟨v, β', Or.inr rfl, hv⟩
    · obtain ⟨hQ, hsQ⟩ := (π v).2.choose_spec
      obtain ⟨hv'', h1 | h1⟩ := hfor v _ hQ hsQ
      · exact psiOf_forget hHH' _ _ _ _ _ hiso' v ⟨_, hv'⟩ _ hQ hsQ (AddEquiv.refl _) (Or.inl rfl) h1
      · exact psiOf_forget hHH' _ _ _ _ _ hiso' v ⟨_, hv'⟩ _ hQ hsQ β' (Or.inr rfl) h1
  · obtain ⟨β, β', π, π', h, h', hfor⟩ := (forget_exceptional M κ hM2 hHH').2
    obtain ⟨hβ, -, hinj, hsurj, -, -⟩ := h
    obtain ⟨hβ', -, hinj', hsurj', -, -⟩ := h'
    obtain ⟨hp, hiso⟩ := classify_0 M H β hβ
    obtain ⟨hp', hiso'⟩ := classify_0 M H' β' hβ'
    refine ⟨psiOf M H _ Eex0_j π, psiOf M H' _ Eex0_j π', ?_, ?_, fun v hv' => ?_⟩
    · refine psiOf_bijective M H _ _ {AddEquiv.refl _, β, β.trans β} π ?_ ?_ hp hiso
      · rintro v v' ⟨γ, hγ, hvv⟩
        apply hinj
        rcases hγ with rfl | rfl | rfl
        · left; rw [hvv, markingMap_refl']
        · exact Or.inr (Or.inl hvv)
        · right; right; rw [hvv, ← markingMap_comp]
      · intro s
        obtain ⟨v, hv | hv | hv⟩ := hsurj s
        · exact ⟨v, AddEquiv.refl _, Or.inl rfl, by rw [hv, markingMap_refl']⟩
        · exact ⟨v, β, Or.inr (Or.inl rfl), hv⟩
        · exact ⟨v, β.trans β, Or.inr (Or.inr rfl), by rw [hv, markingMap_comp]⟩
    · refine psiOf_bijective M H' _ _ {AddEquiv.refl _, β', β'.trans β'} π' ?_ ?_ hp' hiso'
      · rintro v v' ⟨γ, hγ, hvv⟩
        apply hinj'
        rcases hγ with rfl | rfl | rfl
        · left; rw [hvv, markingMap_refl']
        · exact Or.inr (Or.inl hvv)
        · right; right; rw [hvv, ← markingMap_comp]
      · intro s
        obtain ⟨v, hv | hv | hv⟩ := hsurj' s
        · exact ⟨v, AddEquiv.refl _, Or.inl rfl, by rw [hv, markingMap_refl']⟩
        · exact ⟨v, β', Or.inr (Or.inl rfl), hv⟩
        · exact ⟨v, β'.trans β', Or.inr (Or.inr rfl), by rw [hv, markingMap_comp]⟩
    · obtain ⟨hQ, hsQ⟩ := (π v).2.choose_spec
      obtain ⟨hv'', h1 | h1 | h1⟩ := hfor v _ hQ hsQ
      · exact psiOf_forget hHH' _ _ _ _ _ hiso' v ⟨_, hv'⟩ _ hQ hsQ (AddEquiv.refl _) (Or.inl rfl) h1
      · exact psiOf_forget hHH' _ _ _ _ _ hiso' v ⟨_, hv'⟩ _ hQ hsQ β' (Or.inr (Or.inl rfl)) h1
      · exact psiOf_forget hHH' _ _ _ _ _ hiso' v ⟨_, hv'⟩ _ hQ hsQ (β'.trans β')
          (Or.inr (Or.inr rfl)) h1

end Paper60.Descent

#print axioms Paper60.Descent.forgetPair_iso
#print axioms Paper60.Descent.fibres_forget
