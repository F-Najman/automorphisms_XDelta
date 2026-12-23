import Value
import CoeffRingHom
import Theorems.Thm_ModularCurve_exists_qExpFunctionFieldC_gammaH_bot_coe_eq_toricPoint_pow_and_diamondPullbackModL_apply_eq
import Theorems.Thm_WeierstrassCurve_exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j
import Theorems.Thm_ModularCurve_exists_isDiamondPullbackModL_bot_of_natCast_ne_zero

/-!
# Arithmetic descent of the marked embeddings at full level `Γ₁(M)`

Scratch work for Paper 60, §2, after Codex's handoff `Claude-arithmetic-descent.md`
(Claude Opus 5.5, 21 December 2026). Everything is over FLT `6e837e75`.

* `coeffMap_weber`, `diamond_coeffMap_weber`: the Weber generators
  `W t = c₄ (1 + 12 X(ζ ^ t)) / c₆` of the Tate curve satisfy `c_s (W t) = W (t u)` when
  `s ζ = ζ ^ u`, and the diamond `ρ γ` with `gamma0Units γ = u` undoes this.
* `arithmetic_descent`: for `E₀` over `k₀` with transcendental `j`, each point `P` of exact
  order `M` has one embedding `ψ P` over `j` that sends `W 1` to the Weber value of `P`; an
  embedding over `j` is determined by its value on `W 1`; and for every `σ ∈ Aut(Ω/k₀)`
  (which may move the constants), `ψ (σ P) ∘ ρ(γ) ∘ c_s = σ ∘ ψ P`, where `s` is the action of
  `σ` on the constants and `gamma0Units γ` is the cyclotomic character of `s` at `ζ`.

`coeffMap_toricPowerSeries` and `coeffMap_toricPoint` are copied from the ogg-port companion
`CheckPaper60DiamondNormalization` (Paper 60 `3e6eb48`), so that this file needs only FLT.
-/

set_option autoImplicit false

universe u v

open ModularCurve WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixGroups

noncomputable section

namespace Paper60.Descent

open P2MW.S_ModularCurve_exists_algHom_qExpFunctionFieldC_gammaH_bot_comp_eq_iff_and_comp_diamondPullbackModL_of_transcendental_j.P2MKcKronD

theorem coeffMap_toricPowerSeries {K L : Type*} [Field K] [Field L]
    (σ : K →+* L) (a : ℕ → K) (b : ℕ → L) (h : ∀ n, σ (a n) = b n) :
    ModularCurve.coeffMap σ (HahnSeries.ofPowerSeries ℤ K (PowerSeries.mk a)) =
      HahnSeries.ofPowerSeries ℤ L (PowerSeries.mk b) := by
  ext n
  rw [ModularCurve.coeffMap_coeff]
  rcases lt_or_ge n 0 with hn | hn
  · have hnot : n ∉ Set.range (fun m : ℕ => (m : ℤ)) := by
      rintro ⟨m, rfl⟩
      exact absurd (Int.natCast_nonneg m) (not_le.mpr hn)
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range hnot, HahnSeries.embDomain_of_notMem_range hnot, map_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simpa only [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk] using h m

/-- Coefficient transport on the actual Tate toric section applies the same map to its
multiplicative marking. -/
theorem coeffMap_toricPoint {K L : Type*} [Field K] [Field L]
    (σ : K →+* L) (p : ℕ) (ζ : K) :
    let x := ModularCurve.toricPoint K p ζ
    (ModularCurve.coeffMap σ x.1, ModularCurve.coeffMap σ x.2) =
      ModularCurve.toricPoint L p (σ ζ) := by
  dsimp only
  apply Prod.ext
  · simp only [ModularCurve.toricPoint_fst]
    apply coeffMap_toricPowerSeries
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp only [ite_eq_right hm, map_sub, map_mul, map_ofNat, map_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro d hd
        split <;> simp [*]
      · split <;> simp [*, map_sum]
  · simp only [ModularCurve.toricPoint_snd]
    apply coeffMap_toricPowerSeries
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp only [ite_eq_right hm, map_add, map_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro d hd
        split <;> simp [*]
      · split <;> simp [*, map_sum]

/-- With arithmetic Frobenius on the coefficient field, the toric section at `ζ` is
sent to the section at `ζ ^ ℓ`. The hypothesis is the arithmetic primitive-root law. -/

theorem coeffMap_laurentOfInt {K : Type*} [Field K] (s : K →+* K) (p : PowerSeries ℤ) :
    coeffMap s (laurentOfInt K p) = laurentOfInt K p := by
  have hp : p.map (Int.castRingHom K) = PowerSeries.mk fun n => ((PowerSeries.coeff n p : ℤ) : K) := by
    ext n; simp
  rw [laurentOfInt_apply, hp]
  exact coeffMap_toricPowerSeries s _ _ fun n => map_intCast s _

theorem coeffMap_jqModC {K : Type*} [Field K] (s : K →+* K) :
    coeffMap s (jqModC K) = jqModC K := by
  have h : jqModC K = HahnSeries.single (-1 : ℤ) (1 : K) * laurentOfInt K jNum := rfl
  rw [h, map_mul, coeffMap_single, map_one, coeffMap_laurentOfInt]

theorem tateLaurent_c₄_eq (K : Type*) [Field K] :
    (tateLaurent K).c₄ = laurentOfInt K tatePowerSeries.c₄ := by
  change (tatePowerSeries.map (laurentOfInt K)).c₄ = _
  rw [WeierstrassCurve.map_c₄]

theorem tateLaurent_c₆_eq (K : Type*) [Field K] :
    (tateLaurent K).c₆ = laurentOfInt K tatePowerSeries.c₆ := by
  change (tatePowerSeries.map (laurentOfInt K)).c₆ = _
  rw [WeierstrassCurve.map_c₆]

section Weber

variable {K : Type*} [Field K] {M : ℕ} [NeZero M] {ζ : K} (hζ : IsPrimitiveRoot ζ M)

local notation "Fb" => qExpFunctionFieldC K (CohCarrier.GammaH M ⊥)

/-- The normalized Weber function of the Tate curve at the toric point `ζ ^ t`. -/
def weberSeries (K : Type*) [Field K] (M : ℕ) (ζ : K) (t : (ZMod M)ˣ) : LaurentSeries K :=
  (tateLaurent K).c₄ * (1 + 12 * (toricPoint K 1 (ζ ^ (t : ZMod M).val)).1) / (tateLaurent K).c₆

include hζ in
/-- Coefficient Galois on the Weber generators: if `s ζ = ζ ^ u` then `c_s (W t) = W (t u)`. -/
theorem coeffMap_weberSeries (s : K →+* K) (u : (ZMod M)ˣ) (hs : s ζ = ζ ^ (u : ZMod M).val)
    (t : (ZMod M)ˣ) : coeffMap s (weberSeries K M ζ t) = weberSeries K M ζ (t * u) := by
  have hmod : ∀ n : ℕ, ζ ^ (n % M) = ζ ^ n := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n M]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hpow : s (ζ ^ (t : ZMod M).val) = ζ ^ ((t * u : (ZMod M)ˣ) : ZMod M).val := by
    rw [map_pow, hs, ← pow_mul, Units.val_mul, ZMod.val_mul, hmod, mul_comm]
  have hX : coeffMap s (toricPoint K 1 (ζ ^ (t : ZMod M).val)).1 =
      (toricPoint K 1 (ζ ^ ((t * u : (ZMod M)ˣ) : ZMod M).val)).1 := by
    rw [← hpow]
    exact congrArg Prod.fst (coeffMap_toricPoint s 1 _)
  simp only [weberSeries, tateLaurent_c₄_eq, tateLaurent_c₆_eq, map_div₀, map_mul, map_add,
    map_one, map_ofNat, coeffMap_laurentOfInt, hX]

include hζ in
/-- The diamond `ρ γ` with `gamma0Units γ = u` undoes the coefficient twist `c_s` with
`s ζ = ζ ^ u` on the Weber generators. -/
theorem diamond_coeffMap_weber (hM2 : 2 ≤ M) (v₁ : (ZMod M)ˣ → Fb)
    (hv₁ : ∀ t, (v₁ t : LaurentSeries K) = weberSeries K M ζ t)
    (ρ : CongruenceSubgroup.Gamma0 M →* (Fb ≃ₐ[K] Fb)) (hρ : IsDiamondPullbackModL K M ⊥ ρ)
    (s : K →+* K) (γ : CongruenceSubgroup.Gamma0 M)
    (hs : s ζ = ζ ^ (CohCarrier.gamma0Units M γ : ZMod M).val)
    (t : (ZMod M)ˣ) (g : Fb) (hg : (g : LaurentSeries K) = coeffMap s (v₁ t : LaurentSeries K)) :
    ρ γ g = v₁ t := by
  obtain ⟨w₁, w₂, hw₁, hw₂, hwρ⟩ :=
    ModularCurve.exists_qExpFunctionFieldC_gammaH_bot_coe_eq_toricPoint_pow_and_diamondPullbackModL_apply_eq
      K M hM2 ζ hζ
  have hvw : ∀ t, v₁ t = w₁ t := fun t => Subtype.ext ((hv₁ t).trans (hw₁ t).symm)
  have hg' : g = v₁ (t * CohCarrier.gamma0Units M γ) := Subtype.ext (by
    rw [hg, hv₁, hv₁, coeffMap_weberSeries hζ s _ hs])
  rw [hg', hvw, (hwρ ρ hρ γ _).1, mul_inv_cancel_right, ← hvw]

end Weber

/-- Two curves that are equal have coordinate-preserving isomorphic point groups. -/
theorem exists_pointEquiv_of_eq {Ω : Type*} [Field Ω] [DecidableEq Ω] {W₁ W₂ : WeierstrassCurve Ω}
    (h : W₁ = W₂) : ∃ e : W₁.toAffine.Point ≃+ W₂.toAffine.Point,
      ∀ (a b : Ω) (h₁ : W₁.toAffine.Nonsingular a b), ∃ h₂ : W₂.toAffine.Nonsingular a b,
        e (.some a b h₁) = .some a b h₂ := by
  subst h
  exact ⟨AddEquiv.refl _, fun a b h₁ => ⟨h₁, rfl⟩⟩

section Main

variable (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (M : ℕ) [NeZero M]

local notation "Fb" => qExpFunctionFieldC K (CohCarrier.GammaH M ⊥)

/-- **Arithmetic descent at level `Γ₁(M)`.** Let `E₀/k₀` have transcendental `j`, let `k = K(j)`
and `Ω = k̄`. Then:

1. every point `P` of exact order `M` has an embedding `ψ P : Fb → Ω` over `j` which sends each
   Weber generator `W t` to the Weber value `c₄ (12 x(t P) + b₂) / c₆` of `t P`;
2. an embedding over `j` is determined by its value on `W 1`;
3. for every `σ ∈ Aut(Ω/k₀)`, which may move the constants `K` by `s`, and every `γ ∈ Γ₀(M)`
   whose `gamma0Units` is the cyclotomic character of `s` at `ζ`,
   `ψ (σ P) (ρ γ (c_s f)) = σ (ψ P f)` for all `f`;
4. the diamond permutes the family: `ψ P ∘ ρ γ = ψ (a P)`, where `a = (gamma0Units γ)⁻¹` is the
   upper-left entry of `γ`;
5. every embedding over `j` is some `ψ P`. -/
theorem arithmetic_descent (hM2 : 2 ≤ M) (ζ : K) (hζ : IsPrimitiveRoot ζ M)
    (x : Fb) (hx : (x : LaurentSeries K) = jqModC K)
    (v₁ : (ZMod M)ˣ → Fb) (hv₁ : ∀ t, (v₁ t : LaurentSeries K) = weberSeries K M ζ t)
    (k₀ k Ω : Type v) [Field k₀] [Field k] [Field Ω] [DecidableEq Ω] [Algebra K k] [Algebra K Ω]
    [Algebra k Ω] [IsScalarTower K k Ω] [IsAlgClosure k Ω] [Algebra k₀ k] [Algebra k₀ Ω]
    [IsScalarTower k₀ k Ω] (E₀ : WeierstrassCurve k₀) [E₀.IsElliptic]
    (hE : Transcendental K (algebraMap k₀ k E₀.j))
    (hgen : IntermediateField.adjoin K ({algebraMap k₀ k E₀.j} : Set k) = ⊤)
    (ρ : CongruenceSubgroup.Gamma0 M →* (Fb ≃ₐ[K] Fb)) (hρ : IsDiamondPullbackModL K M ⊥ ρ) :
    ∃ ψ : (E₀.baseChange Ω).toAffine.Point → (Fb →ₐ[K] Ω),
      (∀ P, addOrderOf P = M → ψ P x = algebraMap k₀ Ω E₀.j ∧
        ∀ t : (ZMod M)ˣ, ∃ (a b : Ω) (h : (E₀.baseChange Ω).toAffine.Nonsingular a b),
          (t : ZMod M).val • P = .some a b h ∧
          (E₀.baseChange Ω).c₄ * (12 * a + (E₀.baseChange Ω).b₂) =
            (E₀.baseChange Ω).c₆ * ψ P (v₁ t)) ∧
      (∀ φ φ' : Fb →ₐ[K] Ω, φ x = algebraMap k₀ Ω E₀.j → φ' x = algebraMap k₀ Ω E₀.j →
        φ (v₁ 1) = φ' (v₁ 1) → φ = φ') ∧
      (∀ P, addOrderOf P = M → ∀ (σ : Ω ≃ₐ[k₀] Ω) (s : K ≃+* K),
        (∀ r : K, σ (algebraMap K Ω r) = algebraMap K Ω (s r)) →
        ∀ γ : CongruenceSubgroup.Gamma0 M, s ζ = ζ ^ (CohCarrier.gamma0Units M γ : ZMod M).val →
        ∀ f g : Fb, (g : LaurentSeries K) = coeffMap (s : K →+* K) (f : LaurentSeries K) →
          ψ (Point.map (σ : Ω →ₐ[k₀] Ω) P) (ρ γ g) = σ (ψ P f)) ∧
      (∀ P, addOrderOf P = M → ∀ γ : CongruenceSubgroup.Gamma0 M,
        (ψ P).comp (ρ γ).toAlgHom =
          ψ ((((CohCarrier.gamma0Units M γ)⁻¹ : (ZMod M)ˣ) : ZMod M).val • P)) ∧
      (∀ φ : Fb →ₐ[K] Ω, φ x = algebraMap k₀ Ω E₀.j → ∃ P, addOrderOf P = M ∧ φ = ψ P) := by
  classical
  have hM : (M : K) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  let E : WeierstrassCurve k := E₀.baseChange k
  haveI : E.IsElliptic := show (E₀.map _).IsElliptic from inferInstance
  have hEj : E.j = algebraMap k₀ k E₀.j := by
    change (E₀.map (algebraMap k₀ k)).j = _; rw [WeierstrassCurve.map_j]
  have hE' : Transcendental K E.j := hEj ▸ hE
  have hgen' : IntermediateField.adjoin K ({E.j} : Set k) = ⊤ := hEj ▸ hgen
  have hk₀ : ∀ a : k₀, algebraMap k Ω (algebraMap k₀ k a) = algebraMap k₀ Ω a :=
    fun a => (IsScalarTower.algebraMap_apply k₀ k Ω a).symm
  have hWW : E.baseChange Ω = E₀.baseChange Ω := by
    change (E₀.map (algebraMap k₀ k)).map (algebraMap k Ω) = E₀.map (algebraMap k₀ Ω)
    rw [WeierstrassCurve.map_map, ← IsScalarTower.algebraMap_eq]
  have hW2 : (E.baseChange Ω).b₂ = algebraMap k₀ Ω E₀.b₂ := by
    rw [hWW]; change (E₀.map (algebraMap k₀ Ω)).b₂ = _; rw [WeierstrassCurve.map_b₂]
  have hW4 : (E.baseChange Ω).c₄ = algebraMap k₀ Ω E₀.c₄ := by
    rw [hWW]; change (E₀.map (algebraMap k₀ Ω)).c₄ = _; rw [WeierstrassCurve.map_c₄]
  have hW6 : (E.baseChange Ω).c₆ = algebraMap k₀ Ω E₀.c₆ := by
    rw [hWW]; change (E₀.map (algebraMap k₀ Ω)).c₆ = _; rw [WeierstrassCurve.map_c₆]
  have hV2 : (E₀.baseChange Ω).b₂ = algebraMap k₀ Ω E₀.b₂ := by
    change (E₀.map (algebraMap k₀ Ω)).b₂ = _; rw [WeierstrassCurve.map_b₂]
  have hV4 : (E₀.baseChange Ω).c₄ = algebraMap k₀ Ω E₀.c₄ := by
    change (E₀.map (algebraMap k₀ Ω)).c₄ = _; rw [WeierstrassCurve.map_c₄]
  have hV6 : (E₀.baseChange Ω).c₆ = algebraMap k₀ Ω E₀.c₆ := by
    change (E₀.map (algebraMap k₀ Ω)).c₆ = _; rw [WeierstrassCurve.map_c₆]
  have hJ : algebraMap k Ω E.j = algebraMap k₀ Ω E₀.j := by rw [hEj, hk₀]
  have hfixk : ∀ (τ : Ω ≃ₐ[k] Ω) (a : k₀), τ (algebraMap k₀ Ω a) = algebraMap k₀ Ω a :=
    fun τ a => by rw [← hk₀, AlgEquiv.commutes]
  have hjtr : Transcendental K (E₀.baseChange Ω).j := by
    change Transcendental K (E₀.map (algebraMap k₀ Ω)).j
    rw [WeierstrassCurve.map_j, ← hk₀]
    exact (transcendental_algebraMap_iff (algebraMap k Ω).injective).2 hE
  have hc₄ : algebraMap k₀ Ω E₀.c₄ ≠ 0 := hV4 ▸ c₄_ne_zero_of_transcendental_j _ hjtr
  have hc₆ : algebraMap k₀ Ω E₀.c₆ ≠ 0 := hV6 ▸ c₆_ne_zero_of_transcendental_j _ hjtr
  have hcancel : ∀ a a' w w' : Ω,
      algebraMap k₀ Ω E₀.c₄ * (12 * a + algebraMap k₀ Ω E₀.b₂) = algebraMap k₀ Ω E₀.c₆ * w →
      algebraMap k₀ Ω E₀.c₄ * (12 * a' + algebraMap k₀ Ω E₀.b₂) = algebraMap k₀ Ω E₀.c₆ * w' →
      w = w' → a = a' := by
    rintro a a' w w' h h' rfl
    have h0 : algebraMap k₀ Ω E₀.c₄ * (12 * (a - a')) = 0 := by linear_combination h - h'
    have h12 : (12 : Ω) ≠ 0 := by norm_num
    have h3 := (mul_eq_zero.1 h0).resolve_left hc₄
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h12)
  -- The tautological embedding and its value on the Weber generator.
  obtain ⟨P₀, ψ₀, hP₀M, hψ₀x, hstab, horbit, hval⟩ :=
    value_main K M hM x hx k Ω E hE' hgen' ζ hζ hM2 v₁ hv₁
  rw [hJ] at hψ₀x horbit
  obtain ⟨x₀, y₀, h₀, hP₀, hrel₀⟩ := hval 1
  have hP₀xy : P₀ = .some x₀ y₀ h₀ := by
    rw [← hP₀, Units.val_one, val_one_nsmul M (nsmul_of_addOrderOf_eq M hP₀M)]
  rw [hW2, hW4, hW6] at hrel₀
  -- An embedding over `j` is determined by its value on the Weber generator.
  have huniq : ∀ φ φ' : Fb →ₐ[K] Ω, φ x = algebraMap k₀ Ω E₀.j → φ' x = algebraMap k₀ Ω E₀.j →
      φ (v₁ 1) = φ' (v₁ 1) → φ = φ' := by
    intro φ φ' hφ hφ' hv
    obtain ⟨τ, rfl⟩ := horbit φ hφ
    obtain ⟨τ', rfl⟩ := horbit φ' hφ'
    let ν : Ω ≃ₐ[k] Ω := τ'.trans τ.symm
    have hv' : τ (ψ₀ (v₁ 1)) = τ' (ψ₀ (v₁ 1)) := hv
    have hνw : ν (ψ₀ (v₁ 1)) = ψ₀ (v₁ 1) := by
      show τ.symm (τ' _) = _
      rw [← hv', AlgEquiv.symm_apply_apply]
    have hνx : ν x₀ = x₀ := by
      refine hcancel (ν x₀) x₀ (ψ₀ (v₁ 1)) (ψ₀ (v₁ 1)) ?_ hrel₀ rfl
      have := congrArg ν hrel₀
      simpa only [map_mul, map_add, map_ofNat, hfixk, hνw] using this
    have hνP : Point.map (ν : Ω →ₐ[k] Ω) P₀ = P₀ ∨ Point.map (ν : Ω →ₐ[k] Ω) P₀ = -P₀ := by
      rw [hP₀xy, Point.map_some]
      exact (Point.X_eq_iff (h₁ := _) (h₂ := h₀)).1 hνx
    have hνψ := (hstab ν).1 hνP
    ext f
    have h1 : ν (ψ₀ f) = ψ₀ f := congrArg (fun φ : Fb →ₐ[K] Ω => φ f) hνψ
    have h2 : τ.symm (τ' (ψ₀ f)) = ψ₀ f := h1
    show τ (ψ₀ f) = τ' (ψ₀ f)
    conv_lhs => rw [← h2]
    exact AlgEquiv.apply_symm_apply τ _
  -- Every point of exact order `M` has an embedding with its Weber values.
  obtain ⟨e, he⟩ := exists_pointEquiv_of_eq hWW
  have hexist : ∀ P : (E₀.baseChange Ω).toAffine.Point, addOrderOf P = M →
      ∃ φ : Fb →ₐ[K] Ω, φ x = algebraMap k₀ Ω E₀.j ∧
        ∀ t : (ZMod M)ˣ, ∃ (a b : Ω) (h : (E₀.baseChange Ω).toAffine.Nonsingular a b),
          (t : ZMod M).val • P = .some a b h ∧
          algebraMap k₀ Ω E₀.c₄ * (12 * a + algebraMap k₀ Ω E₀.b₂) =
            algebraMap k₀ Ω E₀.c₆ * φ (v₁ t) := by
    intro P hP
    have hP' : addOrderOf (e.symm P) = M := by rw [AddEquiv.addOrderOf_eq, hP]
    obtain ⟨τ, hτ⟩ := WeierstrassCurve.exists_algEquiv_map_eq_of_addOrderOf_eq_of_transcendental_j
      K M hM k Ω E hE' hgen' P₀ (e.symm P) hP₀M hP'
    refine ⟨((τ : Ω →ₐ[k] Ω).restrictScalars K).comp ψ₀, ?_, fun t => ?_⟩
    · show τ (ψ₀ x) = _
      rw [hψ₀x, hfixk]
    obtain ⟨xt, yt, ht, hPt, hrelt⟩ := hval t
    rw [hW2, hW4, hW6] at hrelt
    obtain ⟨h₁, hPτ⟩ : ∃ h₁, e.symm ((t : ZMod M).val • P) = .some (τ xt) (τ yt) h₁ :=
      ⟨_, by rw [map_nsmul, hτ, ← map_nsmul, hPt, Point.map_some]; rfl⟩
    obtain ⟨h₂, he₂⟩ := he _ _ h₁
    refine ⟨τ xt, τ yt, h₂, ?_, ?_⟩
    · rw [← he₂, ← hPτ, AddEquiv.apply_symm_apply]
    · have := congrArg τ hrelt
      simp only [map_mul, map_add, map_ofNat, hfixk] at this
      exact this
  let ψ : (E₀.baseChange Ω).toAffine.Point → (Fb →ₐ[K] Ω) := fun P =>
    if hP : addOrderOf P = M then (hexist P hP).choose else ψ₀
  have hψ : ∀ P (hP : addOrderOf P = M), ψ P = (hexist P hP).choose := fun P hP => dif_pos hP
  have hspec : ∀ P (hP : addOrderOf P = M), ψ P x = algebraMap k₀ Ω E₀.j ∧
      ∀ t : (ZMod M)ˣ, ∃ (a b : Ω) (h : (E₀.baseChange Ω).toAffine.Nonsingular a b),
        (t : ZMod M).val • P = .some a b h ∧
        algebraMap k₀ Ω E₀.c₄ * (12 * a + algebraMap k₀ Ω E₀.b₂) =
          algebraMap k₀ Ω E₀.c₆ * ψ P (v₁ t) := fun P hP => by
    rw [hψ P hP]; exact (hexist P hP).choose_spec
  have hone : ∀ P : (E₀.baseChange Ω).toAffine.Point, addOrderOf P = M →
      (1 : ZMod M).val • P = P := fun P hP =>
    val_one_nsmul M (nsmul_of_addOrderOf_eq M hP)
  -- The same Weber value at the same label forces the same value of the embedding.
  have hsame : ∀ (Q : (E₀.baseChange Ω).toAffine.Point) (w w' : Ω) (a b a' b' : Ω) (h h'),
      Q = .some a b h → Q = .some a' b' h' →
      algebraMap k₀ Ω E₀.c₄ * (12 * a + algebraMap k₀ Ω E₀.b₂) = algebraMap k₀ Ω E₀.c₆ * w →
      algebraMap k₀ Ω E₀.c₄ * (12 * a' + algebraMap k₀ Ω E₀.b₂) = algebraMap k₀ Ω E₀.c₆ * w' →
      w = w' := by
    intro Q w w' a b a' b' h h' hQ hQ' hw hw'
    have ha : a = a' := (Point.some.inj (hQ.symm.trans hQ')).1
    subst ha
    exact mul_left_cancel₀ hc₆ (hw.symm.trans hw')
  obtain ⟨w₁, w₂, hw₁, hw₂, hwρ⟩ :=
    ModularCurve.exists_qExpFunctionFieldC_gammaH_bot_coe_eq_toricPoint_pow_and_diamondPullbackModL_apply_eq
      K M hM2 ζ hζ
  have hvw : ∀ t, v₁ t = w₁ t := fun t => Subtype.ext ((hv₁ t).trans (hw₁ t).symm)
  -- The diamond permutes the family.
  have hdiam : ∀ P, addOrderOf P = M → ∀ γ : CongruenceSubgroup.Gamma0 M,
      (ψ P).comp (ρ γ).toAlgHom =
        ψ ((((CohCarrier.gamma0Units M γ)⁻¹ : (ZMod M)ˣ) : ZMod M).val • P) := by
    intro P hP γ
    set u := (CohCarrier.gamma0Units M γ)⁻¹ with hu
    have hQ : addOrderOf ((u : ZMod M).val • P) = M := by
      rw [Nat.Coprime.addOrderOf_nsmul (by rw [hP]; exact (ZMod.val_coe_unit_coprime u).symm), hP]
    refine huniq _ _ ?_ (hspec _ hQ).1 ?_
    · show ψ P (ρ γ x) = _
      rw [rho_apply_eq_of_coe_eq_jqModC hρ x hx γ]; exact (hspec P hP).1
    · show ψ P (ρ γ (v₁ 1)) = _
      rw [hvw, (hwρ ρ hρ γ 1).1, one_mul, ← hu, ← hvw]
      obtain ⟨a, b, h, hPa, hra⟩ := (hspec P hP).2 u
      obtain ⟨a', b', h', hPa', hra'⟩ := (hspec _ hQ).2 1
      rw [Units.val_one, hone _ hQ] at hPa'
      rw [hvw] at hra'
      exact hsame _ _ _ a b a' b' h h' hPa hPa' hra hra'
  -- Every embedding over `j` belongs to the family.
  have hexh : ∀ φ : Fb →ₐ[K] Ω, φ x = algebraMap k₀ Ω E₀.j → ∃ P, addOrderOf P = M ∧ φ = ψ P := by
    intro φ hφ
    obtain ⟨τ, rfl⟩ := horbit φ hφ
    have hQ : addOrderOf (e (Point.map (τ : Ω →ₐ[k] Ω) P₀)) = M := by
      rw [AddEquiv.addOrderOf_eq, addOrderOf_injective _ (Point.map_injective _), hP₀M]
    refine ⟨_, hQ, huniq _ _ ?_ (hspec _ hQ).1 ?_⟩
    · show τ (ψ₀ x) = _
      rw [hψ₀x, hfixk]
    obtain ⟨h₁, hPτ⟩ : ∃ h₁, Point.map (τ : Ω →ₐ[k] Ω) P₀ = .some (τ x₀) (τ y₀) h₁ :=
      ⟨_, by rw [hP₀xy, Point.map_some]; rfl⟩
    obtain ⟨h₂, he₂⟩ := he _ _ h₁
    obtain ⟨a', b', h', hPa', hra'⟩ := (hspec _ hQ).2 1
    rw [Units.val_one, hone _ hQ, hPτ, he₂] at hPa'
    have hτrel := congrArg τ hrel₀
    simp only [map_mul, map_add, map_ofNat, hfixk] at hτrel
    exact hsame _ _ _ _ _ a' b' h₂ h' rfl hPa' hτrel hra'
  refine ⟨ψ, fun P hP => ?_, huniq, ?_, hdiam, hexh⟩
  · rw [hV2, hV4, hV6]; exact hspec P hP
  intro P hP σ s hs γ hsγ f g hg
  obtain ⟨c, hc⟩ :=
    P2MW.S_ModularCurve_exists_ringHom_qExpFunctionFieldC_coe_eq_coeffMap.solution
      (s : K →+* K) (CohCarrier.GammaH M ⊥)
  set P' := Point.map (σ : Ω →ₐ[k₀] Ω) P with hP'def
  have hP' : addOrderOf P' = M := by
    rw [hP'def, addOrderOf_injective _ (Point.map_injective _), hP]
  obtain ⟨hψPx, hTP⟩ := hspec P hP
  obtain ⟨a, b, hab, hPab, hrelP⟩ := hTP 1
  rw [Units.val_one, hone P hP] at hPab
  obtain ⟨hψP'x, hTP'⟩ := hspec P' hP'
  obtain ⟨a', b', hab', hPab', hrelP'⟩ := hTP' 1
  rw [Units.val_one, hone P' hP'] at hPab'
  have ha' : a' = σ a := by
    have h1 : P' = Point.map (σ : Ω →ₐ[k₀] Ω) (.some a b hab) := by rw [hP'def, hPab]
    rw [Point.map_some, hPab'] at h1
    exact (Point.some.inj h1).1
  have hcK : ∀ r : K, c (algebraMap K Fb r) = algebraMap K Fb (s r) := fun r =>
    Subtype.ext (by rw [hc]; exact coeffMap_algebraMap (s : K →+* K) r)
  let φ : Fb →ₐ[K] Ω :=
    { toRingHom := ((σ.symm : Ω ≃ₐ[k₀] Ω) : Ω →+* Ω).comp
        (((ψ P' : Fb →ₐ[K] Ω) : Fb →+* Ω).comp (((ρ γ : Fb ≃ₐ[K] Fb) : Fb →+* Fb).comp c))
      commutes' := fun r => by
        show σ.symm (ψ P' (ρ γ (c (algebraMap K Fb r)))) = algebraMap K Ω r
        rw [hcK, AlgEquiv.commutes, AlgHom.commutes, ← hs, AlgEquiv.symm_apply_apply] }
  have hφ_apply : ∀ f, φ f = σ.symm (ψ P' (ρ γ (c f))) := fun f => rfl
  have hcx : c x = x := Subtype.ext (by rw [hc, hx, coeffMap_jqModC])
  have hφx : φ x = algebraMap k₀ Ω E₀.j := by
    rw [hφ_apply, hcx, rho_apply_eq_of_coe_eq_jqModC hρ x hx γ, hψP'x, AlgEquiv.commutes]
  have hφv : φ (v₁ 1) = ψ P (v₁ 1) := by
    rw [hφ_apply, diamond_coeffMap_weber hζ hM2 v₁ hv₁ ρ hρ (s : K →+* K) γ hsγ 1 (c (v₁ 1)) (hc _),
      AlgEquiv.symm_apply_eq]
    apply mul_left_cancel₀ hc₆
    rw [← hrelP', ha']
    have := congrArg σ hrelP
    simpa only [map_mul, map_add, map_ofNat, AlgEquiv.commutes] using this
  have hφeq : φ = ψ P := huniq φ (ψ P) hφx hψPx hφv
  have hcf : c f = g := Subtype.ext ((hc f).trans hg.symm)
  rw [← hcf]
  have := congrArg (fun φ' : Fb →ₐ[K] Ω => σ (φ' f)) hφeq
  simp only [hφ_apply, AlgEquiv.apply_symm_apply] at this
  exact this

end Main

end Paper60.Descent

#print axioms Paper60.Descent.coeffMap_weberSeries
#print axioms Paper60.Descent.diamond_coeffMap_weber
#print axioms Paper60.Descent.arithmetic_descent
