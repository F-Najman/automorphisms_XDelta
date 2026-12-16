import Paper60.OpusFour.MobiusReduction

/-! # Lifting a split reduction of a monic integral polynomial to characteristic zero

Let `P ∈ ℤ[X]` be monic of degree `n` and let `S` list `n` distinct roots of `P` modulo a prime
`p`. Let `A` be the ring of algebraic integers in `ℂ` and `Q` a maximal ideal of `A` above `p`
(lying over), with residue field `k = A/Q`. Reduction modulo `Q` sends the multiset of complex
roots of `P` (which lie in `A`) to the multiset `S` pushed into `k` along `𝔽_p → k`, by unique
factorization of `P mod Q`. Hence the complex roots can be listed as `ι(L)` with `L ⊆ A` reducing
to `S` in the given order (`exists_lift`), and they are distinct.

`stabCountF_map`: the stabilizer count of `OpusFour.Mobius` does not change along an injective
homomorphism of fields. With `OpusFour.Mobius.ncard_images_le_reduction` this bounds the Möbius
permutations of the complex roots by the count modulo `p` (`ncard_images_le_of_split`). -/

namespace Paper60.OpusBases.Lift

open Polynomial Paper60.OpusFour.Mobius

theorem product_map {α β γ δ : Type*} (f : α → γ) (g : β → δ) (l₁ : List α) (l₂ : List β) :
    (l₁.map f).product (l₂.map g) = (l₁.product l₂).map (Prod.map f g) := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    simp only [List.product] at ih ⊢
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih, List.map_append, List.map_map,
      List.map_map]
    rfl

section Invariance

variable {k₁ k₂ : Type*} [Field k₁] [Field k₂] [DecidableEq k₁] [DecidableEq k₂]

omit [DecidableEq k₁] [DecidableEq k₂] in
theorem crossF_map (ψ : k₁ →+* k₂) (a b c z : k₁) :
    crossF (ψ a) (ψ b) (ψ c) (ψ z) = ψ (crossF a b c z) := by
  simp [crossF, map_mul, map_sub, map_inv₀]

/-- The triple map. -/
def T3 (ψ : k₁ →+* k₂) (t : k₁ × k₁ × k₁) : k₂ × k₂ × k₂ := (ψ t.1, ψ t.2.1, ψ t.2.2)

theorem keyF_map (ψ : k₁ →+* k₂) (R : List k₁) (t : k₁ × k₁ × k₁) :
    keyF (R.map ψ) (T3 ψ t) = (keyF R t).map ψ := by
  unfold keyF T3
  rw [List.filter_map, List.map_map, List.map_map]
  have hf : ((fun z : k₂ ↦ decide (z ≠ ψ t.1 ∧ z ≠ ψ t.2.1 ∧ z ≠ ψ t.2.2)) ∘ ψ) =
      fun z ↦ decide (z ≠ t.1 ∧ z ≠ t.2.1 ∧ z ≠ t.2.2) := by
    funext z
    simp [ψ.injective.eq_iff]
  rw [hf]
  refine List.map_congr_left fun z _ ↦ ?_
  simp only [Function.comp_apply]
  exact crossF_map ψ _ _ _ _

theorem triplesF_map (ψ : k₁ →+* k₂) (R : List k₁) :
    triplesF (R.map ψ) = (triplesF R).map (T3 ψ) := by
  unfold triplesF
  rw [product_map, product_map, List.filter_map]
  have hT : Prod.map ψ (Prod.map ψ ψ) = T3 ψ := rfl
  rw [hT]
  congr 1
  apply List.filter_congr
  intro t _
  simp [T3, ψ.injective.eq_iff]

theorem perm_map_iff (ψ : k₁ →+* k₂) (L M : List k₁) :
    (L.map ψ).Perm (M.map ψ) ↔ L.Perm M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map ψ⟩
  rw [List.perm_iff_count] at h ⊢
  intro a
  have := h (ψ a)
  rwa [List.count_map_of_injective _ _ ψ.injective, List.count_map_of_injective _ _ ψ.injective]
    at this

/-- **The stabilizer count is invariant under an injective homomorphism of fields.** -/
theorem stabCountF_map (ψ : k₁ →+* k₂) (R : List k₁) : stabCountF (R.map ψ) = stabCountF R := by
  match R with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest =>
    simp only [List.map_cons, stabCountF]
    rw [← List.map_cons, ← List.map_cons, ← List.map_cons, triplesF_map, List.countP_map]
    apply List.countP_congr
    intro t _
    simp only [Function.comp_apply]
    rw [show (ψ a, ψ b, ψ c) = T3 ψ (a, b, c) from rfl, keyF_map, keyF_map]
    simp [perm_map_iff]

end Invariance

section Lift

theorem map_prod_X_sub_C {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Multiset R) :
    Polynomial.map φ (M.map fun a ↦ X - C a).prod = ((M.map φ).map fun a ↦ X - C a).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  simp

variable (P : ℤ[X]) (p : ℕ) [hp : Fact p.Prime]

set_option maxHeartbeats 1000000 in
/-- **Lifting the roots.** If a monic `P ∈ ℤ[X]` has the distinct roots `S` modulo `p` and
`#S = deg P`, its complex roots are distinct and are `ι(L)` for a list `L` in a ring `A ⊆ ℂ`
whose reduction to a field `k ⊇ 𝔽_p` is `S`. -/
theorem exists_lift (hmon : P.Monic) (S : List (ZMod p)) (hS : S.Nodup)
    (hlen : S.length = P.natDegree)
    (hroots : ∀ s ∈ S, (P.map (Int.castRingHom (ZMod p))).IsRoot s) :
    ∃ (A : Type) (_ : CommRing A) (ι : A →+* ℂ) (_ : Function.Injective ι)
      (k : Type) (_ : Field k) (φ : A →+* k) (ψ : ZMod p →+* k) (L : List A),
      L.map φ = S.map ψ ∧ (L.map ι).Nodup ∧
        (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z ↔ z ∈ L.map ι) ∧
        (P.map (Int.castRingHom ℂ)).roots.Nodup := by
  classical
  let A := integralClosure ℤ ℂ
  let ι : A →+* ℂ := A.val.toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  -- a maximal ideal above `p`
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp.out).irreducible
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A)
    (Ideal.span {(p : ℤ)}) (by
      intro x hx
      rw [RingHom.mem_ker] at hx
      have h := congrArg ι hx
      rw [map_zero] at h
      have hx0 : x = 0 := by
        have : ι (algebraMap ℤ A x) = (x : ℂ) := by simp [ι]
        rw [this] at h
        exact_mod_cast h
      rw [hx0]
      exact Ideal.zero_mem _)
  let k := A ⧸ Q
  let : Field k := Ideal.Quotient.field Q
  let φ : A →+* k := Ideal.Quotient.mk Q
  have hpQ : ((p : ℤ) : A) ∈ Q := by
    have : (p : ℤ) ∈ Q.under ℤ := by rw [hQ]; exact Ideal.subset_span rfl
    simpa [Ideal.under, Ideal.mem_comap] using this
  have hp0 : ((p : ℕ) : k) = 0 := by
    have : φ ((p : ℤ) : A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpQ
    simpa [φ] using this
  let : CharP k p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero hp.out hp0)
  let ψ : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  have hψ : Function.Injective ψ := ψ.injective
  -- the complex roots
  set Pc := P.map (Int.castRingHom ℂ) with hPcdef
  have hPc : Pc.Monic := hmon.map _
  have hdegc : Pc.natDegree = P.natDegree := hmon.natDegree_map _
  have hcard : Multiset.card Pc.roots = Pc.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits Pc)
  have hint : ∀ z ∈ Pc.roots, IsIntegral ℤ z := by
    intro z hz
    refine ⟨P, hmon, ?_⟩
    rw [eval₂_eq_eval_map, algebraMap_int_eq]
    exact (mem_roots hPc.ne_zero).mp hz
  let MA : Multiset A := Pc.roots.attach.map fun z ↦ ⟨z.1, hint z.1 z.2⟩
  have hMA : MA.map ι = Pc.roots := by
    simp only [MA, Multiset.map_map, Function.comp_def]
    exact Multiset.attach_map_val _
  have hcomp : ι.comp (algebraMap ℤ A) = Int.castRingHom ℂ := RingHom.ext_int _ _
  have hfacA : P.map (algebraMap ℤ A) = (MA.map fun a ↦ X - C a).prod := by
    apply Polynomial.map_injective ι hι
    rw [Polynomial.map_map, hcomp, Polynomial.map_multiset_prod, Multiset.map_map]
    have : (Polynomial.map ι ∘ fun a : A ↦ X - C a) = (fun z : ℂ ↦ X - C z) ∘ ι := by
      funext a
      simp
    rw [this, ← Multiset.map_map, hMA]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPc hcard).symm
  have hfack1 : P.map (Int.castRingHom k) = ((MA.map φ).map fun a ↦ X - C a).prod := by
    rw [← map_prod_X_sub_C φ MA, ← hfacA, Polynomial.map_map,
      show φ.comp (algebraMap ℤ A) = Int.castRingHom k from RingHom.ext_int _ _]
  set Pp := P.map (Int.castRingHom (ZMod p))
  have hPp : Pp.Monic := hmon.map _
  have hfacp : Pp = ((S : Multiset (ZMod p)).map fun s ↦ X - C s).prod := by
    have hle : (S : Multiset (ZMod p)) ≤ Pp.roots :=
      (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hS)).mpr fun s hs ↦
        (mem_roots hPp.ne_zero).mpr (hroots s hs)
    have hdvd : ((S : Multiset (ZMod p)).map fun s ↦ X - C s).prod ∣ Pp :=
      (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans
        (prod_multiset_X_sub_C_dvd Pp)
    refine eq_of_monic_of_dvd_of_natDegree_le
      (monic_multiset_prod_of_monic _ _ fun s _ ↦ monic_X_sub_C s) hPp hdvd ?_
    rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card, hlen, hmon.natDegree_map]
  have hfack2 : P.map (Int.castRingHom k) =
      (((S : Multiset (ZMod p)).map ψ).map fun a ↦ X - C a).prod := by
    rw [← map_prod_X_sub_C ψ, ← hfacp, Polynomial.map_map,
      show ψ.comp (Int.castRingHom (ZMod p)) = Int.castRingHom k from RingHom.ext_int _ _]
  have hmult : MA.map φ = (S : Multiset (ZMod p)).map ψ := by
    have h := congrArg roots (hfack1.symm.trans hfack2)
    rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at h
  have hnd : (MA.map φ).Nodup := by
    rw [hmult]
    exact (Multiset.coe_nodup.mpr hS).map hψ
  have hex : ∀ s ∈ S, ∃ r ∈ MA, φ r = ψ s := by
    intro s hs
    have h : ψ s ∈ MA.map φ := by
      rw [hmult]
      exact Multiset.mem_map_of_mem ψ (Multiset.mem_coe.mpr hs)
    exact Multiset.mem_map.mp h
  let g : ZMod p → A := fun s ↦ if h : ∃ r ∈ MA, φ r = ψ s then h.choose else 0
  have hg : ∀ s ∈ S, g s ∈ MA ∧ φ (g s) = ψ s := by
    intro s hs
    simp only [g, dite_cond_eq_true (eq_true (hex s hs))]
    exact (hex s hs).choose_spec
  have hLφ : (S.map g).map φ = S.map ψ := by
    rw [List.map_map]
    exact List.map_congr_left fun s hs ↦ (hg s hs).2
  have hLnd : ((S.map g).map ι).Nodup := by
    have h1 : ((S.map g).map φ).Nodup := by
      rw [hLφ]
      exact hS.map hψ
    exact (h1.of_map φ).map hι
  refine ⟨A, inferInstance, ι, hι, k, inferInstance, φ, ψ, S.map g, hLφ, hLnd, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      have hzr : z ∈ Pc.roots := (mem_roots hPc.ne_zero).mpr hz
      let r : A := ⟨z, hint z hzr⟩
      have hr : r ∈ MA := Multiset.mem_map.mpr ⟨⟨z, hzr⟩, Multiset.mem_attach _ _, rfl⟩
      have hφr : φ r ∈ (S : Multiset (ZMod p)).map ψ := by
        rw [← hmult]
        exact Multiset.mem_map_of_mem φ hr
      obtain ⟨s, hs, hsr⟩ := Multiset.mem_map.mp hφr
      have hs' : s ∈ S := Multiset.mem_coe.mp hs
      have hgr : g s = r :=
        Multiset.inj_on_of_nodup_map hnd _ (hg s hs').1 _ hr ((hg s hs').2.trans hsr)
      refine List.mem_map.mpr ⟨g s, List.mem_map_of_mem hs', ?_⟩
      rw [hgr]
      rfl
    · intro hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
      have h2 : ι (g s) ∈ Pc.roots := by
        rw [← hMA]
        exact Multiset.mem_map_of_mem _ (hg s hs).1
      exact (mem_roots hPc.ne_zero).mp h2
  · rw [← hMA]
    exact (Multiset.Nodup.of_map φ hnd).map hι

end Lift

/-- **The Möbius permutations of the complex roots** of a monic integral polynomial that splits
into distinct linear factors modulo `p` are at most the stabilizer count modulo `p`. -/
theorem ncard_images_le_of_split (P : ℤ[X]) (p : ℕ) [Fact p.Prime] (hmon : P.Monic)
    (s₁ s₂ s₃ : ZMod p) (rest : List (ZMod p)) (hS : (s₁ :: s₂ :: s₃ :: rest).Nodup)
    (hlen : (s₁ :: s₂ :: s₃ :: rest).length = P.natDegree)
    (hroots : ∀ s ∈ s₁ :: s₂ :: s₃ :: rest, (P.map (Int.castRingHom (ZMod p))).IsRoot s) :
    ∃ R : List ℂ, R.Nodup ∧ (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z ↔ z ∈ R) ∧
      (P.map (Int.castRingHom ℂ)).roots.Nodup ∧ 3 ≤ R.length ∧
      (images R).ncard ≤ stabCountF (s₁ :: s₂ :: s₃ :: rest) := by
  classical
  obtain ⟨A, _, ι, hι, k, _, φ, ψ, L, hLφ, hLnd, hiff, hrnd⟩ :=
    exists_lift P p hmon _ hS hlen hroots
  obtain ⟨a, b, c, rest', rfl⟩ : ∃ a b c rest', L = a :: b :: c :: rest' := by
    have hl : L.length = (s₁ :: s₂ :: s₃ :: rest).length := by
      rw [← List.length_map (f := φ), hLφ, List.length_map]
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest'⟩⟩⟩ <;> simp at hl ⊢
  refine ⟨(a :: b :: c :: rest').map ι, hLnd, hiff, hrnd, by simp, ?_⟩
  have hn : ((a :: b :: c :: rest').map φ).Nodup := by
    rw [hLφ]
    exact hS.map ψ.injective
  calc (images ((a :: b :: c :: rest').map ι)).ncard
      ≤ stabCountF ((a :: b :: c :: rest').map φ) := ncard_images_le_reduction ι hι φ a b c rest' hn
    _ = stabCountF ((s₁ :: s₂ :: s₃ :: rest).map ψ) := by rw [hLφ]
    _ = stabCountF (s₁ :: s₂ :: s₃ :: rest) := stabCountF_map ψ _

end Paper60.OpusBases.Lift

#print axioms Paper60.OpusBases.Lift.stabCountF_map
#print axioms Paper60.OpusBases.Lift.exists_lift
#print axioms Paper60.OpusBases.Lift.ncard_images_le_of_split
