import Paper60.OpusBases.Lift

/-! # Split reductions of polynomials over `ℤ[θ]`, `θ² = θ + 1`, and Möbius maps between two sets

This extends `OpusBases.Lift` (monic polynomials over `ℤ`) to two monic polynomials
`U = U₀ + θU₁`, `W = W₀ + θW₁` over `ℤ[θ]` with `θ² = θ + 1` (for Table 1, row 3, `θ = (1 + √5)/2`).

* `lift_one`: a monic polynomial `P_A` over a subring `A ⊆ ℂ` whose complex roots lie in `A` and
  whose reduction to a field `k` is `P_p` pushed along `𝔽_p → k`, with `P_p` split into distinct
  linear factors with roots `S`: the complex roots are `ι(L)` with `L` reducing to `S` in order.
* `exists_lift_two`: with `A` the algebraic integers and a maximal ideal `Q` above `p`, the image
  `ρ` of `θ` in `A/Q` is one of the two roots `r₁, r₂` of `X² − X − 1` modulo `p`. So the complex
  roots of `U` and of `W` lift the roots of `U₀ + rU₁` and `W₀ + rW₁` modulo `p` for the same
  `r ∈ {r₁, r₂}` (and the same `Q`).
* `iso_reduction`: if a Möbius map over `ℂ` maps `ι(R)` into `ι(R')` (`R`, `R'` of equal length
  with distinct reductions), then some ordered triple of points of `φ(R')` has the cross ratios of
  the first three points of `φ(R)` (`isoCountF` is positive). `isoCountF_map` makes the count
  independent of the field. -/

namespace Paper60.OpusBases.T1R3.LiftG

open Polynomial Paper60.OpusFour.Mobius Paper60.OpusBases.Lift

/-! ### Lifting the roots of a monic polynomial over a subring of `ℂ` -/

set_option maxHeartbeats 1000000 in
/-- **Lifting the roots** of a monic `P_A ∈ A[X]` whose reduction splits modulo `p`. -/
theorem lift_one {A : Type} [CommRing A] {k : Type} [Field k] (ι : A →+* ℂ)
    (hι : Function.Injective ι) (φ : A →+* k) {p : ℕ} [Fact p.Prime] (ψ : ZMod p →+* k)
    (PA : A[X]) (hPA : PA.Monic) (Pp : (ZMod p)[X]) (hPp : Pp.Monic) (hφ : PA.map φ = Pp.map ψ)
    (hmem : ∀ z, (PA.map ι).IsRoot z → ∃ a, ι a = z)
    (S : List (ZMod p)) (hS : S.Nodup) (hlen : S.length = PA.natDegree)
    (hroots : ∀ s ∈ S, Pp.IsRoot s) :
    ∃ L : List A, L.map φ = S.map ψ ∧ (L.map ι).Nodup ∧
      ∀ z : ℂ, (PA.map ι).IsRoot z ↔ z ∈ L.map ι := by
  classical
  set Pc := PA.map ι with hPcdef
  have hPc : Pc.Monic := hPA.map _
  have hcard : Multiset.card Pc.roots = Pc.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits Pc)
  have hpre : ∀ z ∈ Pc.roots, ∃ a, ι a = z := fun z hz ↦ hmem z ((mem_roots hPc.ne_zero).mp hz)
  choose! pre hpre' using hpre
  let MA : Multiset A := Pc.roots.attach.map fun z ↦ pre z.1
  have hMA : MA.map ι = Pc.roots := by
    simp only [MA, Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.attach_map_val Pc.roots]
    exact Multiset.map_congr rfl fun z _ ↦ hpre' z.1 z.2
  have hfacA : PA = (MA.map fun a ↦ X - C a).prod := by
    apply Polynomial.map_injective ι hι
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    have : (Polynomial.map ι ∘ fun a : A ↦ X - C a) = (fun z : ℂ ↦ X - C z) ∘ ι := by
      funext a
      simp
    rw [this, ← Multiset.map_map, hMA]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPc hcard).symm
  have hfack1 : PA.map φ = ((MA.map φ).map fun a ↦ X - C a).prod := by
    rw [← map_prod_X_sub_C φ MA, ← hfacA]
  have hfacp : Pp = ((S : Multiset (ZMod p)).map fun s ↦ X - C s).prod := by
    have hle : (S : Multiset (ZMod p)) ≤ Pp.roots :=
      (Multiset.le_iff_subset (Multiset.coe_nodup.mpr hS)).mpr fun s hs ↦
        (mem_roots hPp.ne_zero).mpr (hroots s hs)
    have hdvd : ((S : Multiset (ZMod p)).map fun s ↦ X - C s).prod ∣ Pp :=
      (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hle)).trans
        (prod_multiset_X_sub_C_dvd Pp)
    have hdeg : Pp.natDegree = PA.natDegree := by
      have h1 := congrArg natDegree hφ
      rw [hPA.natDegree_map, hPp.natDegree_map] at h1
      exact h1.symm
    refine eq_of_monic_of_dvd_of_natDegree_le
      (monic_multiset_prod_of_monic _ _ fun s _ ↦ monic_X_sub_C s) hPp hdvd ?_
    rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.coe_card, hlen, hdeg]
  have hfack2 : PA.map φ = (((S : Multiset (ZMod p)).map ψ).map fun a ↦ X - C a).prod := by
    rw [← map_prod_X_sub_C ψ, ← hfacp, hφ]
  have hmult : MA.map φ = (S : Multiset (ZMod p)).map ψ := by
    have h := congrArg roots (hfack1.symm.trans hfack2)
    rwa [roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at h
  have hnd : (MA.map φ).Nodup := by
    rw [hmult]
    exact (Multiset.coe_nodup.mpr hS).map ψ.injective
  have hex : ∀ s ∈ S, ∃ r ∈ MA, φ r = ψ s := by
    intro s hs
    have h : ψ s ∈ MA.map φ := by
      rw [hmult]
      exact Multiset.mem_map_of_mem ψ (Multiset.mem_coe.mpr hs)
    exact Multiset.mem_map.mp h
  let g : ZMod p → A := fun s ↦ if h : ∃ r ∈ MA, φ r = ψ s then h.choose else 0
  have hg : ∀ s ∈ S, g s ∈ MA ∧ φ (g s) = ψ s := by
    intro s hs
    simp only [g, dite_eq_left_of_eq_true (eq_true (hex s hs))]
    exact (hex s hs).choose_spec
  have hLφ : (S.map g).map φ = S.map ψ := by
    rw [List.map_map]
    exact List.map_congr_left fun s hs ↦ (hg s hs).2
  have hLnd : ((S.map g).map ι).Nodup := by
    have h1 : ((S.map g).map φ).Nodup := by
      rw [hLφ]
      exact hS.map ψ.injective
    exact (h1.of_map φ).map hι
  refine ⟨S.map g, hLφ, hLnd, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · have hzr : z ∈ Pc.roots := (mem_roots hPc.ne_zero).mpr hz
    have hr : pre z ∈ MA := Multiset.mem_map.mpr ⟨⟨z, hzr⟩, Multiset.mem_attach _ _, rfl⟩
    have hφr : φ (pre z) ∈ (S : Multiset (ZMod p)).map ψ := by
      rw [← hmult]
      exact Multiset.mem_map_of_mem φ hr
    obtain ⟨s, hs, hsr⟩ := Multiset.mem_map.mp hφr
    have hs' : s ∈ S := Multiset.mem_coe.mp hs
    have hgr : g s = pre z :=
      Multiset.inj_on_of_nodup_map hnd _ (hg s hs').1 _ hr ((hg s hs').2.trans hsr)
    refine List.mem_map.mpr ⟨g s, List.mem_map_of_mem hs', ?_⟩
    rw [hgr, hpre' z hzr]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    have h2 : ι (g s) ∈ Pc.roots := by
      rw [← hMA]
      exact Multiset.mem_map_of_mem _ (hg s hs).1
    exact (mem_roots hPc.ne_zero).mp h2

/-! ### Two polynomials over `ℤ[θ]` -/

/-- `P₀ + c P₁` over a commutative ring. -/
noncomputable def twist {R : Type*} [CommRing R] (P0 P1 : ℤ[X]) (c : R) : R[X] :=
  P0.map (Int.castRingHom R) + C c * P1.map (Int.castRingHom R)

theorem twist_monic {R : Type*} [CommRing R] [Nontrivial R] {P0 P1 : ℤ[X]} (h0 : P0.Monic)
    (h1 : P1.natDegree < P0.natDegree) (c : R) :
    (twist P0 P1 c).Monic ∧ (twist P0 P1 c).natDegree = P0.natDegree := by
  have hlt : degree (C c * P1.map (Int.castRingHom R)) < degree (P0.map (Int.castRingHom R)) := by
    apply degree_lt_degree
    rw [h0.natDegree_map]
    exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_map_le).trans_lt h1)
  refine ⟨(h0.map _).add_of_left hlt, ?_⟩
  rw [twist, natDegree_add_eq_left_of_degree_lt hlt, h0.natDegree_map]

theorem twist_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P0 P1 : ℤ[X]) (c : R) :
    (twist P0 P1 c).map f = twist P0 P1 (f c) := by
  simp only [twist, Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_map]
  congr 2 <;> congr 1 <;> exact RingHom.ext_int _ _

theorem twist_eval {R : Type*} [CommRing R] (P0 P1 : ℤ[X]) (c z : R) :
    (twist P0 P1 c).eval z =
      (P0.map (Int.castRingHom R)).eval z + c * (P1.map (Int.castRingHom R)).eval z := by
  simp [twist]

set_option maxHeartbeats 1000000 in
/-- **Lifting the roots of two polynomials over `ℤ[θ]` through the same prime.** -/
theorem exists_lift_two (θ : ℂ) (hθ : θ ^ 2 = θ + 1) (p : ℕ) [hp : Fact p.Prime]
    (r₁ r₂ : ZMod p) (hsum : r₁ + r₂ = 1) (hprod : r₁ * r₂ = -1)
    (U0 U1 W0 W1 : ℤ[X]) (hU : U0.Monic) (hU1 : U1.natDegree < U0.natDegree)
    (hW : W0.Monic) (hW1 : W1.natDegree < W0.natDegree)
    (SU₁ SU₂ SW₁ SW₂ : List (ZMod p))
    (hSU₁ : SU₁.Nodup ∧ SU₁.length = U0.natDegree ∧ ∀ s ∈ SU₁, (twist U0 U1 r₁).IsRoot s)
    (hSU₂ : SU₂.Nodup ∧ SU₂.length = U0.natDegree ∧ ∀ s ∈ SU₂, (twist U0 U1 r₂).IsRoot s)
    (hSW₁ : SW₁.Nodup ∧ SW₁.length = W0.natDegree ∧ ∀ s ∈ SW₁, (twist W0 W1 r₁).IsRoot s)
    (hSW₂ : SW₂.Nodup ∧ SW₂.length = W0.natDegree ∧ ∀ s ∈ SW₂, (twist W0 W1 r₂).IsRoot s) :
    ∃ (A : Type) (_ : CommRing A) (ι : A →+* ℂ) (_ : Function.Injective ι)
      (k : Type) (_ : Field k) (φ : A →+* k) (ψ : ZMod p →+* k) (LU LW : List A),
      (LU.map ι).Nodup ∧ (LW.map ι).Nodup ∧
      (∀ z : ℂ, (twist U0 U1 θ).IsRoot z ↔ z ∈ LU.map ι) ∧
      (∀ z : ℂ, (twist W0 W1 θ).IsRoot z ↔ z ∈ LW.map ι) ∧
      ((LU.map φ = SU₁.map ψ ∧ LW.map φ = SW₁.map ψ) ∨
        (LU.map φ = SU₂.map ψ ∧ LW.map φ = SW₂.map ψ)) := by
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
  -- `θ` in `A` and its reduction
  have hθint : IsIntegral ℤ θ := by
    refine ⟨X ^ 2 - X - 1, ?_, ?_⟩
    · have : (X ^ 2 - X - 1 : ℤ[X]) = X ^ 2 + (-X - 1) := by ring
      rw [this]
      apply Monic.add_of_left (monic_X_pow 2)
      rw [degree_X_pow]
      exact (degree_sub_le _ _).trans_lt (by
        rw [degree_neg, degree_X, degree_one]; norm_num)
    · simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
      linear_combination hθ
  let tA : A := ⟨θ, hθint⟩
  have htA : ι tA = θ := rfl
  have htA2 : tA ^ 2 = tA + 1 := by
    apply hι
    simp only [map_pow, map_add, map_one, htA]
    exact hθ
  set ρ := φ tA with hρ
  have hρ2 : (ρ - ψ r₁) * (ρ - ψ r₂) = 0 := by
    have e1 : ρ ^ 2 = ρ + 1 := by rw [hρ, ← map_pow, htA2, map_add, map_one]
    have e2 : ψ r₁ + ψ r₂ = 1 := by rw [← map_add, hsum, map_one]
    have e3 : ψ r₁ * ψ r₂ = -1 := by rw [← map_mul, hprod, map_neg, map_one]
    linear_combination e1 - ρ * e2 + e3
  -- roots of a monic polynomial over `A` are in `A`
  have hmem : ∀ PA : A[X], PA.Monic → ∀ z, (PA.map ι).IsRoot z → ∃ a, ι a = z := by
    intro PA hPA z hz
    have hzA : IsIntegral A z := ⟨PA, hPA, by
      rw [eval₂_eq_eval_map]
      exact hz⟩
    exact ⟨⟨z, isIntegral_trans z hzA⟩, rfl⟩
  -- lifting one polynomial for a given reduction of `θ`
  have hone : ∀ (P0 P1 : ℤ[X]) (_ : P0.Monic) (_ : P1.natDegree < P0.natDegree) (r : ZMod p)
      (_ : ρ = ψ r) (S : List (ZMod p)) (_ : S.Nodup ∧ S.length = P0.natDegree ∧
        ∀ s ∈ S, (twist P0 P1 r).IsRoot s),
      ∃ L : List A, L.map φ = S.map ψ ∧ (L.map ι).Nodup ∧
        ∀ z : ℂ, (twist P0 P1 θ).IsRoot z ↔ z ∈ L.map ι := by
    intro P0 P1 h0 h1 r hr S ⟨hS, hlen, hroots⟩
    obtain ⟨hmA, hdA⟩ := twist_monic h0 h1 tA
    obtain ⟨hmp, -⟩ := twist_monic h0 h1 r
    have hφ : (twist P0 P1 tA).map φ = (twist P0 P1 r).map ψ := by
      rw [twist_map, twist_map, ← hρ, hr]
    obtain ⟨L, hL1, hL2, hL3⟩ := lift_one ι hι φ ψ (twist P0 P1 tA) hmA (twist P0 P1 r) hmp hφ
      (hmem _ hmA) S hS (by rw [hlen, hdA]) hroots
    refine ⟨L, hL1, hL2, fun z ↦ ?_⟩
    rw [← hL3, twist_map, htA]
  rcases mul_eq_zero.mp hρ2 with h | h
  · obtain ⟨LU, hU1', hU2', hU3'⟩ := hone U0 U1 hU hU1 r₁ (sub_eq_zero.mp h) SU₁ hSU₁
    obtain ⟨LW, hW1', hW2', hW3'⟩ := hone W0 W1 hW hW1 r₁ (sub_eq_zero.mp h) SW₁ hSW₁
    exact ⟨A, inferInstance, ι, hι, k, inferInstance, φ, ψ, LU, LW, hU2', hW2', hU3', hW3',
      Or.inl ⟨hU1', hW1'⟩⟩
  · obtain ⟨LU, hU1', hU2', hU3'⟩ := hone U0 U1 hU hU1 r₂ (sub_eq_zero.mp h) SU₂ hSU₂
    obtain ⟨LW, hW1', hW2', hW3'⟩ := hone W0 W1 hW hW1 r₂ (sub_eq_zero.mp h) SW₂ hSW₂
    exact ⟨A, inferInstance, ι, hι, k, inferInstance, φ, ψ, LU, LW, hU2', hW2', hU3', hW3',
      Or.inr ⟨hU1', hW1'⟩⟩

/-! ### Möbius maps from one set onto another -/

section Iso

variable {F : Type*} [Field F] [DecidableEq F]

/-- The number of ordered triples of distinct points of `R'` whose cross ratios with the other
points of `R'` agree, as a multiset, with those of the first three points of `R`. -/
def isoCountF (R R' : List F) : ℕ :=
  match R with
  | a :: b :: c :: _ => (triplesF R').countP fun t ↦ decide ((keyF R' t).Perm (keyF R (a, b, c)))
  | _ => 0

/-- `isoCountF` over `ZMod p`, for kernel evaluation. -/
def isoCount {p : ℕ} (R R' : List (ZMod p)) : ℕ :=
  match R with
  | a :: b :: c :: _ => (OpusFour.Sextics.triples R').countP fun t ↦
      decide ((OpusFour.Sextics.key R' t).Perm (OpusFour.Sextics.key R (a, b, c)))
  | _ => 0

theorem isoCount_eq_isoCountF {p : ℕ} [Fact p.Prime] (a b c : ZMod p) (rest R' : List (ZMod p)) :
    isoCount (a :: b :: c :: rest) R' = isoCountF (a :: b :: c :: rest) R' := rfl

omit [DecidableEq F] in
/-- **The count is invariant under an injective homomorphism of fields.** -/
theorem isoCountF_map {k₁ k₂ : Type*} [Field k₁] [Field k₂] [DecidableEq k₁] [DecidableEq k₂]
    (ψ : k₁ →+* k₂) (R R' : List k₁) : isoCountF (R.map ψ) (R'.map ψ) = isoCountF R R' := by
  match R with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest =>
    simp only [List.map_cons, isoCountF]
    rw [triplesF_map, List.countP_map]
    apply List.countP_congr
    intro t _
    simp only [Function.comp_apply]
    rw [show (ψ a, ψ b, ψ c) = T3 ψ (a, b, c) from rfl, ← List.map_cons, ← List.map_cons,
      ← List.map_cons, keyF_map, keyF_map]
    simp [perm_map_iff]

variable {A K : Type*} [CommRing A] [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- **A Möbius map from `ι(R)` into `ι(R')` gives a matching triple modulo `p`.** -/
theorem iso_reduction (ι : A →+* K) (hι : Function.Injective ι) (φ : A →+* F)
    (a b c : A) (rest R' : List A) (hR : ((a :: b :: c :: rest).map φ).Nodup)
    (hR' : (R'.map φ).Nodup) (hlen : R'.length = rest.length + 3)
    (a' b' c' d' : K) (hdet : a' * d' - b' * c' ≠ 0)
    (hfin : ∀ z ∈ (a :: b :: c :: rest).map ι, c' * z + d' ≠ 0)
    (hmaps : ∀ z ∈ (a :: b :: c :: rest).map ι, mob a' b' c' d' z ∈ R'.map ι) :
    0 < isoCountF ((a :: b :: c :: rest).map φ) (R'.map φ) := by
  classical
  set R : List A := a :: b :: c :: rest with hRdef
  have hφinj : ∀ x ∈ R, ∀ y ∈ R, φ x = φ y → x = y := List.inj_on_of_nodup_map hR
  have hφinj' : ∀ x ∈ R', ∀ y ∈ R', φ x = φ y → x = y := List.inj_on_of_nodup_map hR'
  have ha : a ∈ R := by simp [R]
  have hb : b ∈ R := by simp [R]
  have hc : c ∈ R := by simp [R]
  have hab : φ a ≠ φ b := fun h ↦ by have := hφinj a ha b hb h; subst this; simp [R] at hR
  have hac : φ a ≠ φ c := fun h ↦ by have := hφinj a ha c hc h; subst this; simp [R] at hR
  have hbc : φ b ≠ φ c := fun h ↦ by have := hφinj b hb c hc h; subst this; simp [R] at hR
  have hιne : ∀ x ∈ R, ∀ y ∈ R, φ x ≠ φ y → ι x - ι y ≠ 0 := fun x _ y _ h e ↦
    h (by rw [hι (sub_eq_zero.mp e)])
  have hιne' : ∀ x ∈ R', ∀ y ∈ R', φ x ≠ φ y → ι x - ι y ≠ 0 := fun x _ y _ h e ↦
    h (by rw [hι (sub_eq_zero.mp e)])
  have hφne : ∀ x y : A, φ x ≠ φ y → φ x - φ y ≠ 0 := fun x y h e ↦ h (sub_eq_zero.mp e)
  have hfin' (r : A) (hr : r ∈ R) : c' * ι r + d' ≠ 0 := hfin (ι r) (List.mem_map_of_mem hr)
  have hπ (r : A) (hr : r ∈ R) : ∃ s ∈ R', ι s = mob a' b' c' d' (ι r) := by
    obtain ⟨s, hs, e⟩ := List.mem_map.mp (hmaps (ι r) (List.mem_map_of_mem hr))
    exact ⟨s, hs, e⟩
  choose π hπR hπe using hπ
  have hπinj : ∀ x (hx : x ∈ R) y (hy : y ∈ R), π x hx = π y hy → x = y := by
    intro x hx y hy h
    apply hι
    apply mob_inj hdet (hfin' x hx) (hfin' y hy)
    rw [← hπe x hx, ← hπe y hy, h]
  have hφπ : ∀ x (hx : x ∈ R) y (hy : y ∈ R), φ x ≠ φ y → φ (π x hx) ≠ φ (π y hy) :=
    fun x hx y hy h e ↦ h (by rw [hπinj x hx y hy (hφinj' _ (hπR x hx) _ (hπR y hy) e)])
  have h1 := hφπ a ha b hb hab
  have h2 := hφπ a ha c hc hac
  have h3 := hφπ b hb c hc hbc
  -- the reduced cross ratios
  have hcross : ∀ z (hz : z ∈ R), φ z ≠ φ c →
      crossF (φ (π a ha)) (φ (π b hb)) (φ (π c hc)) (φ (π z hz)) =
        crossF (φ a) (φ b) (φ c) (φ z) := by
    intro z hz hzc
    have hK := cross_mob a' b' c' d' hdet (hfin' a ha) (hfin' b hb) (hfin' c hc) (hfin' z hz)
      (fun e ↦ hzc (by rw [hι e])) (fun e ↦ hab (by rw [hι e]))
    rw [← hπe a ha, ← hπe b hb, ← hπe c hc, ← hπe z hz] at hK
    rw [crossF_eq_iff (hιne' _ (hπR z hz) _ (hπR c hc) (hφπ z hz c hc hzc))
      (hιne' _ (hπR b hb) _ (hπR a ha) (hφπ b hb a ha (Ne.symm hab)))
      (hιne z hz c hc hzc) (hιne b hb a ha (Ne.symm hab))] at hK
    simp only [← map_sub, ← map_mul] at hK
    have hA := congrArg φ (hι hK)
    simp only [map_sub, map_mul] at hA
    rw [crossF_eq_iff (hφne _ _ (hφπ z hz c hc hzc)) (hφne _ _ (hφπ b hb a ha (Ne.symm hab)))
      (hφne _ _ hzc) (hφne _ _ (Ne.symm hab))]
    exact hA
  -- `π` maps `R` onto `R'`
  let πR : A → A := fun x ↦ if hx : x ∈ R then π x hx else x
  have hπR' : ∀ x (hx : x ∈ R), πR x = π x hx := fun x hx ↦ by simp [πR, hx]
  have hperm : (R.map πR).Perm R' := by
    have hnd : (R.map πR).Nodup := by
      refine List.Nodup.map_on (fun x hx y hy e ↦ ?_) (List.Nodup.of_map φ hR)
      rw [hπR' x hx, hπR' y hy] at e
      exact hπinj x hx y hy e
    have hsub : R.map πR ⊆ R' := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [hπR' x hx]
      exact hπR x hx
    exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp [R, hlen])
  let Pt : F × F × F → F → Bool := fun t z ↦ decide (z ≠ t.1 ∧ z ≠ t.2.1 ∧ z ≠ t.2.2)
  let t' : F × F × F := (φ (π a ha), φ (π b hb), φ (π c hc))
  have hcg : ∀ z ∈ R, ((Pt t' ∘ φ) ∘ πR) z = (Pt (φ a, φ b, φ c) ∘ φ) z := by
    intro z hz
    have i (w : A) (hw : w ∈ R) : φ (π z hz) = φ (π w hw) ↔ φ z = φ w :=
      ⟨fun e ↦ by rw [hπinj z hz w hw (hφinj' _ (hπR z hz) _ (hπR w hw) e)],
        fun e ↦ by have := hφinj z hz w hw e; subst this; rfl⟩
    simp only [Function.comp_apply, Pt, t', hπR' z hz, ne_eq, i a ha, i b hb, i c hc]
  have hf : (R'.filter (Pt t' ∘ φ)).Perm ((R.filter (Pt (φ a, φ b, φ c) ∘ φ)).map πR) := by
    have h := (hperm.filter (Pt t' ∘ φ)).symm
    rw [List.filter_map, List.filter_congr hcg] at h
    exact h
  have hkey : (keyF (R'.map φ) t').Perm (keyF (R.map φ) (φ a, φ b, φ c)) := by
    change (((R'.map φ).filter (Pt t')).map (crossF t'.1 t'.2.1 t'.2.2)).Perm
      (((R.map φ).filter (Pt (φ a, φ b, φ c))).map (crossF (φ a) (φ b) (φ c)))
    rw [List.filter_map, List.filter_map, List.map_map, List.map_map]
    refine (hf.map _).trans ?_
    rw [List.map_map]
    refine List.Perm.of_eq (List.map_congr_left fun z hz ↦ ?_)
    have hz' := List.mem_filter.mp hz
    have hne : φ z ≠ φ a ∧ φ z ≠ φ b ∧ φ z ≠ φ c := by simpa [Pt] using hz'.2
    simp only [Function.comp_apply, hπR' z hz'.1]
    exact hcross z hz'.1 hne.2.2
  have hmemT : t' ∈ triplesF (R'.map φ) :=
    List.mem_filter.mpr ⟨List.mem_product.mpr ⟨List.mem_map_of_mem (hπR a ha),
      List.mem_product.mpr ⟨List.mem_map_of_mem (hπR b hb), List.mem_map_of_mem (hπR c hc)⟩⟩,
      by simp [t', h1, h2, h3]⟩
  have hgoal : isoCountF ((a :: b :: c :: rest).map φ) (R'.map φ) =
      (triplesF (R'.map φ)).countP fun t ↦
        decide ((keyF (R'.map φ) t).Perm (keyF (R.map φ) (φ a, φ b, φ c))) := by
    simp only [hRdef, List.map_cons, isoCountF]
  rw [hgoal, List.countP_pos_iff]
  exact ⟨t', hmemT, by simpa using hkey⟩

end Iso

end Paper60.OpusBases.T1R3.LiftG

#print axioms Paper60.OpusBases.T1R3.LiftG.lift_one
#print axioms Paper60.OpusBases.T1R3.LiftG.exists_lift_two
#print axioms Paper60.OpusBases.T1R3.LiftG.isoCountF_map
#print axioms Paper60.OpusBases.T1R3.LiftG.iso_reduction
