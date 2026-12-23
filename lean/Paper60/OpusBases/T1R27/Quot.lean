import Paper60.OpusBases.T1R27.Base
import Paper60.OpusBases.T1R27.SexticData

/-! # Table 1, row 27: the genus-2 quotients of `X₀(54)`

Let `ℓ ≤ T` be a normal subgroup of order `3` of `A = Aut_ℂ ℂ(w, t)`. By `line_cases` it fixes
`x = w/t` or `x = tw`; it also fixes `W = w³`. Put `Y = 2W + x³ − 8`, resp. `Y = 2W + 1 + x³`.
Then `Y² = x⁶ − 20x³ + 64`, resp. `Y² = x⁶ + 34x³ + 1` (`model₁`, `model₂`).

The field `E₀ = ℂ(x, Y)` lies in the fixed field of `ℓ`, and `ℂ(w, t) = E₀(w)` with `w³ ∈ E₀`, so
`[ℂ(w, t) : E₀] ≤ 3 = |ℓ| = [ℂ(w, t) : ℂ(w, t)^ℓ]` (Artin). Hence the fixed field is `ℂ(x, Y)`
(`fixedField_eq`), and by the Möbius counts of `SexticData` it has at most `2 · 6 = 12`
automorphisms (`card_aut_fixedField_le`). -/

namespace Paper60.OpusBases.T1R27

open TauCeti Polynomial Paper60.OpusBases
open Paper60.IndependentWork.QuadraticMobius (Model)
open scoped IntermediateField

noncomputable section

attribute [local instance] X54.finite_field

local notation "ι" => algebraMap ℂ X54.L54
local notation "tt" => X54.t
local notation "ww" => X54.w

/-- **Artin**: the fixed field of a finite group of automorphisms has codegree its order. -/
theorem finrank_fixedField {K : Type*} [Field K] [Algebra ℂ K] (H : Subgroup (K ≃ₐ[ℂ] K))
    [Finite H] : Module.finrank (IntermediateField.fixedField H) K = Nat.card H := by
  have := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card H K

/-- **A model of a subfield bounds its automorphisms.** If an intermediate field `F` of `K/ℂ` is
`ℂ(x, Y)` with `x` transcendental and `Y² = P(x)`, `P` monic of degree `6` and split with distinct
roots modulo `p`, then `F` has at most `2 · stabCount` automorphisms. -/
theorem card_aut_le_of_model {K : Type*} [Field K] [Algebra ℂ K] {F : IntermediateField ℂ K}
    {x Y : K} (hF : F = ℂ⟮x, Y⟯) (hx : Transcendental ℂ x) (P : ℤ[X]) (hmon : P.Monic)
    (hdeg : P.natDegree = 6) (p : ℕ) [Fact p.Prime] (s₁ s₂ s₃ : ZMod p) (rest : List (ZMod p))
    (hS : (s₁ :: s₂ :: s₃ :: rest).Nodup)
    (hlen : (s₁ :: s₂ :: s₃ :: rest).length = P.natDegree)
    (hroots : ∀ s ∈ s₁ :: s₂ :: s₃ :: rest, (P.map (Int.castRingHom (ZMod p))).IsRoot s)
    (hY : Y ^ 2 = aeval x (P.map (Int.castRingHom ℂ))) :
    Finite (F ≃ₐ[ℂ] F) ∧
      Nat.card (F ≃ₐ[ℂ] F) ≤ 2 * OpusFour.Mobius.stabCountF (s₁ :: s₂ :: s₃ :: rest) := by
  obtain ⟨R, hRnd, hRiff, hrnd, h3, hcount⟩ :=
    Lift.ncard_images_le_of_split P p hmon s₁ s₂ s₃ rest hS hlen hroots
  set Pc := P.map (Int.castRingHom ℂ)
  have hdegC : Pc.natDegree = 6 := by rw [hmon.natDegree_map, hdeg]
  have hne : Pc ≠ 0 := (hmon.map (Int.castRingHom ℂ)).ne_zero
  have hsq : Squarefree Pc :=
    ((nodup_roots_iff_of_splits hne (IsAlgClosed.splits Pc)).mp hrnd).squarefree
  subst hF
  have hxF : x ∈ ℂ⟮x, Y⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  have hYF : Y ∈ ℂ⟮x, Y⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
  let x' : ℂ⟮x, Y⟯ := ⟨x, hxF⟩
  let Y' : ℂ⟮x, Y⟯ := ⟨Y, hYF⟩
  have hx' : Transcendental ℂ x' := fun h ↦ hx (h.algHom (ℂ⟮x, Y⟯).val)
  have hgen' : ℂ⟮x', Y'⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hmap : (ℂ⟮x', Y'⟯).map (ℂ⟮x, Y⟯).val = ℂ⟮x, Y⟯ := by
      rw [IntermediateField.adjoin_map]
      congr 1
      simp [Set.image_insert_eq, x', Y']
    have hz : (z : K) ∈ (ℂ⟮x', Y'⟯).map (ℂ⟮x, Y⟯).val := by rw [hmap]; exact z.2
    rw [IntermediateField.mem_map] at hz
    obtain ⟨s, hs, hsz⟩ := hz
    have : s = z := Subtype.ext hsz
    rwa [← this]
  have hY' : Y' ^ 2 = aeval x' Pc := by
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, x', Y']
    rw [hY]
    exact Polynomial.aeval_algHom_apply (ℂ⟮x, Y⟯).val x' Pc
  have m : Model Pc x' Y' := ⟨hx', hY', hgen'⟩
  have h := Branch.card_algEquiv_le m hsq (by omega) (by rw [hdegC]; exact ⟨3, by norm_num⟩)
    R hRnd hRiff h3
  refine ⟨?_, by omega⟩
  have hpos : 0 < Pc.natDegree := by omega
  have hgL : TauCeti.genus ℂ ℂ⟮x, Y⟯ = 2 := by rw [m.genus hsq hpos, hdegC]
  have h2' := m.finrank hsq hpos
  have hFL : IsFunctionField ℂ ℂ⟮x, Y⟯ := by
    have : FiniteDimensional ℂ⟮x'⟯ ℂ⟮x, Y⟯ := FiniteDimensional.of_finrank_pos (by omega)
    exact IsFunctionField.of_finiteDimensional_adjoin hx'
  exact finite_algEquiv_of_two_le_genus hFL isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [hgL])

/-- `[ℂ(w, t) : E₀] ≤ 3` when `w³ ∈ E₀` and `t ∈ E₀(w)`. -/
theorem finrank_le_three (E₀ : IntermediateField ℂ X54.L54) (hW : ww ^ 3 ∈ E₀)
    (ht : tt ∈ (IntermediateField.adjoin E₀ {ww}).restrictScalars ℂ) :
    FiniteDimensional E₀ X54.L54 ∧ Module.finrank E₀ X54.L54 ≤ 3 := by
  let W' : E₀ := ⟨ww ^ 3, hW⟩
  have hroot : aeval ww (X ^ 3 - C W' : E₀[X]) = 0 := by
    simp [W']
  have hmon : (X ^ 3 - C W' : E₀[X]).Monic := monic_X_pow_sub_C W' (by norm_num)
  have hint : IsIntegral E₀ ww := ⟨_, hmon, by rw [← aeval_def]; exact hroot⟩
  have htop : IntermediateField.adjoin E₀ {ww} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℂ
    rw [IntermediateField.restrictScalars_top, eq_top_iff, ← X54.adjoin_eq_top,
      IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact IntermediateField.mem_adjoin_simple_self E₀ ww
    · exact ht
  have hfr : Module.finrank E₀ X54.L54 = (minpoly E₀ ww).natDegree := by
    rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint]
  have hle : (minpoly E₀ ww).natDegree ≤ 3 := by
    have hd := minpoly.dvd E₀ ww hroot
    have := Polynomial.natDegree_le_of_dvd hd hmon.ne_zero
    rwa [natDegree_X_pow_sub_C] at this
  have hpos : 0 < Module.finrank E₀ X54.L54 := by rw [hfr]; exact minpoly.natDegree_pos hint
  exact ⟨Module.finite_of_finrank_pos hpos, hfr ▸ hle⟩

/-- **The fixed field is `E₀`** once `E₀` is fixed, contains `w³` and `t ∈ E₀(w)`. -/
theorem fixedField_eq (ℓ : Subgroup A54) (hℓ : Nat.card ℓ = 3) (E₀ : IntermediateField ℂ X54.L54)
    (hE : E₀ ≤ IntermediateField.fixedField ℓ) (hW : ww ^ 3 ∈ E₀)
    (ht : tt ∈ (IntermediateField.adjoin E₀ {ww}).restrictScalars ℂ) :
    E₀ = IntermediateField.fixedField ℓ := by
  obtain ⟨hfd, hle⟩ := finrank_le_three E₀ hW ht
  apply IntermediateField.eq_of_le_of_finrank_le' hE
  rw [finrank_fixedField, hℓ]
  exact hle

theorem transcendental_of_quadratic {x : X54.L54} (a₁ a₀ b₁ b₀ : ℂ)
    (hrel : ∀ c : ℂ, x = ι c → (ww ^ 3) ^ 2 + ι (a₁ * c ^ 3 + a₀) * ww ^ 3 + ι (b₁ * c ^ 3 + b₀) = 0) :
    Transcendental ℂ x := by
  apply X13ModelWork.SexticExtension.transcendental_of_notMem_range
  rintro ⟨c, rfl⟩
  have h := hrel c rfl
  generalize a₁ * c ^ 3 + a₀ = u at h
  generalize b₁ * c ^ 3 + b₀ = v at h
  apply X54.transcendental_w
  refine ⟨X ^ 6 + C u * X ^ 3 + C v, ?_, ?_⟩
  · have : (X ^ 6 + C u * X ^ 3 + C v : ℂ[X]).natDegree = 6 := by compute_degree!
    exact Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [this]; norm_num)
  · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination h

theorem rel₁ : (ww ^ 3) ^ 2 + ((ww / tt) ^ 3 - 8) * ww ^ 3 + (ww / tt) ^ 3 = 0 := by
  have ht0 := X54.t_ne_zero
  have hx : ww / tt * tt = ww := div_mul_cancel₀ _ ht0
  have h : tt ^ 3 * ((ww ^ 3) ^ 2 + ((ww / tt) ^ 3 - 8) * ww ^ 3 + (ww / tt) ^ 3) = 0 := by
    have e : tt ^ 3 * ((ww ^ 3) ^ 2 + ((ww / tt) ^ 3 - 8) * ww ^ 3 + (ww / tt) ^ 3) =
        ww ^ 3 * (tt ^ 3 * (ww ^ 3 - 8) + ww ^ 3 + 1) +
          ((ww / tt * tt) ^ 3 - ww ^ 3) * (ww ^ 3 + 1) := by
      ring
    rw [e, X54.curve, hx]
    ring
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 ht0)

theorem rel₂ : (ww ^ 3) ^ 2 + (1 + (tt * ww) ^ 3) * ww ^ 3 - 8 * (tt * ww) ^ 3 = 0 := by
  have e : (ww ^ 3) ^ 2 + (1 + (tt * ww) ^ 3) * ww ^ 3 - 8 * (tt * ww) ^ 3 =
      ww ^ 3 * (tt ^ 3 * (ww ^ 3 - 8) + ww ^ 3 + 1) := by
    ring
  rw [e, X54.curve, mul_zero]

/-- The model of the first quotient: `x = w/t`, `Y = 2w³ + x³ − 8`, `Y² = x⁶ − 20x³ + 64`. -/
theorem model₁ : let x := ww / tt
    (2 * ww ^ 3 + x ^ 3 - 8) ^ 2 = aeval x (Sextic.P1.map (Int.castRingHom ℂ)) := by
  intro x
  have hrel := rel₁
  simp only [Sextic.P1, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_mul, map_X, Polynomial.map_ofNat, map_add, map_sub, map_mul,
    map_pow, aeval_X, map_ofNat]
  linear_combination 4 * hrel

/-- The model of the second quotient: `x = tw`, `Y = 2w³ + 1 + x³`, `Y² = x⁶ + 34x³ + 1`. -/
theorem model₂ : let x := tt * ww
    (2 * ww ^ 3 + 1 + x ^ 3) ^ 2 = aeval x (Sextic.P2.map (Int.castRingHom ℂ)) := by
  intro x
  have hrel := rel₂
  simp only [Sextic.P2, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_mul, map_X, Polynomial.map_ofNat, Polynomial.map_one, map_add,
    map_mul, map_pow, aeval_X, map_one, map_ofNat]
  linear_combination 4 * hrel

theorem two_ne : (2 : X54.L54) ≠ 0 := by
  have h := (algebraMap ℂ X54.L54).injective.ne (two_ne_zero : (2 : ℂ) ≠ 0)
  rwa [map_ofNat, map_zero] at h

theorem fixes_W {ℓ : Subgroup A54} (hℓT : ℓ ≤ T) {σ : A54} (hσ : σ ∈ ℓ) : σ (ww ^ 3) = ww ^ 3 :=
  hℓT hσ

/-- **The quotient by a normal line of `T` has at most `12` automorphisms.** -/
theorem card_aut_fixedField_le (ℓ : Subgroup A54) [ℓ.Normal] (hℓT : ℓ ≤ T)
    (hℓ : Nat.card ℓ = 3) :
    Finite (IntermediateField.fixedField ℓ ≃ₐ[ℂ] IntermediateField.fixedField ℓ) ∧
    Nat.card (IntermediateField.fixedField ℓ ≃ₐ[ℂ] IntermediateField.fixedField ℓ) ≤ 12 := by
  have ht0 := X54.t_ne_zero
  have hw0 := w_ne_zero
  rcases line_cases ℓ hℓT hℓ with hfix | hfix
  · -- `x = w/t`
    set x := ww / tt with hxdef
    set Y := 2 * ww ^ 3 + x ^ 3 - 8 with hYdef
    have hx0 : x ≠ 0 := div_ne_zero hw0 ht0
    have hE : ℂ⟮x, Y⟯ ≤ IntermediateField.fixedField ℓ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · exact (IntermediateField.mem_fixedField_iff _ _).mpr hfix
      · show _ ∈ IntermediateField.fixedField ℓ
        rw [IntermediateField.mem_fixedField_iff]
        intro f hf
        simp only [Y, map_sub, map_add, map_mul, map_pow, map_ofNat, hfix f hf]
        rw [← map_pow, fixes_W hℓT hf]
    have hxE : x ∈ ℂ⟮x, Y⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
    have hYE : Y ∈ ℂ⟮x, Y⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
    have hW : ww ^ 3 ∈ ℂ⟮x, Y⟯ := by
      have : ww ^ 3 = (Y - x ^ 3 + 8) / 2 := by
        rw [eq_div_iff two_ne, hYdef]; ring
      rw [this]
      refine div_mem (add_mem (sub_mem hYE (pow_mem hxE 3)) ?_) ?_
      · simp
      · simp
    have ht : tt ∈ (IntermediateField.adjoin ℂ⟮x, Y⟯ {ww}).restrictScalars ℂ := by
      have hxx : x ∈ (IntermediateField.adjoin ℂ⟮x, Y⟯ {ww}).restrictScalars ℂ :=
        IntermediateField.algebraMap_mem (IntermediateField.adjoin ℂ⟮x, Y⟯ {ww}) ⟨x, hxE⟩
      have hww : ww ∈ (IntermediateField.adjoin ℂ⟮x, Y⟯ {ww}).restrictScalars ℂ :=
        IntermediateField.mem_adjoin_simple_self _ ww
      have : tt = ww / x := by rw [hxdef]; field_simp
      rw [this]
      exact div_mem hww hxx
    have hF := (fixedField_eq ℓ hℓ _ hE hW ht).symm
    have hx : Transcendental ℂ x := transcendental_of_quadratic 1 (-8) 1 0 (fun c hc ↦ by
      have h := rel₁
      rw [← hxdef, hc] at h
      simp only [map_add, map_pow, map_neg, map_ofNat, one_mul, add_zero]
      linear_combination h)
    have h := card_aut_le_of_model hF hx Sextic.P1 Sextic.P1_monic Sextic.P1_natDegree 31 8 9 14
      [16, 18, 28] Sextic.P1_nodup (by rw [Sextic.P1_natDegree]; rfl) Sextic.P1_roots model₁
    rw [Sextic.P1_stab] at h
    exact h
  · -- `x = tw`
    set x := tt * ww with hxdef
    set Y := 2 * ww ^ 3 + 1 + x ^ 3 with hYdef
    have hx0 : x ≠ 0 := mul_ne_zero ht0 hw0
    have hE : ℂ⟮x, Y⟯ ≤ IntermediateField.fixedField ℓ := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · exact (IntermediateField.mem_fixedField_iff _ _).mpr hfix
      · show _ ∈ IntermediateField.fixedField ℓ
        rw [IntermediateField.mem_fixedField_iff]
        intro f hf
        simp only [Y, map_add, map_mul, map_pow, map_ofNat, map_one, hfix f hf]
        rw [← map_pow, fixes_W hℓT hf]
    have hxE : x ∈ ℂ⟮x, Y⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
    have hYE : Y ∈ ℂ⟮x, Y⟯ := IntermediateField.subset_adjoin ℂ _ (by simp)
    have hW : ww ^ 3 ∈ ℂ⟮x, Y⟯ := by
      have : ww ^ 3 = (Y - 1 - x ^ 3) / 2 := by
        rw [eq_div_iff two_ne, hYdef]; ring
      rw [this]
      refine div_mem (sub_mem (sub_mem hYE (one_mem _)) (pow_mem hxE 3)) ?_
      simp
    have ht : tt ∈ (IntermediateField.adjoin ℂ⟮x, Y⟯ {ww}).restrictScalars ℂ := by
      have hxx : x ∈ (IntermediateField.adjoin ℂ⟮x, Y⟯ {ww}).restrictScalars ℂ :=
        IntermediateField.algebraMap_mem (IntermediateField.adjoin ℂ⟮x, Y⟯ {ww}) ⟨x, hxE⟩
      have hww : ww ∈ (IntermediateField.adjoin ℂ⟮x, Y⟯ {ww}).restrictScalars ℂ :=
        IntermediateField.mem_adjoin_simple_self _ ww
      have : tt = x / ww := by rw [hxdef]; field_simp
      rw [this]
      exact div_mem hxx hww
    have hF := (fixedField_eq ℓ hℓ _ hE hW ht).symm
    have hx : Transcendental ℂ x := transcendental_of_quadratic 1 1 (-8) 0 (fun c hc ↦ by
      have h := rel₂
      rw [← hxdef, hc] at h
      simp only [map_add, map_mul, map_pow, map_one, map_neg, map_ofNat, one_mul, add_zero]
      linear_combination h)
    have h := card_aut_le_of_model hF hx Sextic.P2 Sextic.P2_monic Sextic.P2_natDegree 79 27 41 43
      [63, 68, 74] Sextic.P2_nodup (by rw [Sextic.P2_natDegree]; rfl) Sextic.P2_roots model₂
    rw [Sextic.P2_stab] at h
    exact h

end

end Paper60.OpusBases.T1R27
