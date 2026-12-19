import Paper60.OpusBases.X54.Classification
import Paper60.OpusBases.T1R27.Group

/-! # Table 1, row 27: the automorphism group of the function field of `X₀(54)`

In the model `t³(w³ − 8) + w³ + 1 = 0` of `X₀(54)` (`X54.Model`), with `A = Aut_ℂ(ℂ(w, t))` of
order `36` (`card_A`):

* `Stab = {σ : ℂ(σ w) = ℂ(w)}` (automorphisms preserving the ruling `w`) has order `18`, at most
  three automorphisms fix `ℂ(w)`, in fact exactly three (`card_stab`, `card_fixW`), and some `ρ`
  exchanges the rulings, `ℂ(ρ t) = ℂ(w)` (`exists_swap`).
* `T = {σ : σ(w³) = w³}` consists of the maps `(t, w) ↦ (α t, β w)`, `α³ = β³ = 1` (`T_apply`);
  it has order `9` (`card_T`), it is normal (`T_normal`) and contains every element of order
  dividing `3` (`mem_T_of_cube`).
* A normal subgroup `ℓ ≤ T` of order `3` fixes `w/t` or `tw` (`line_cases`): the lines
  `α = 1` and `β = 1` are exchanged by `ρ`. -/

namespace Paper60.OpusBases.T1R27

open TauCeti Polynomial Paper60.OpusBases
open scoped IntermediateField

noncomputable section

local instance : CompactSpace X54.Y :=
  X54.H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X54.Y :=
  X54.H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] X54.finite_field

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The automorphism group of the function field of `X₀(54)`. -/
abbrev A54 := X54.L54 ≃ₐ[ℂ] X54.L54

local notation "ι" => algebraMap ℂ X54.L54
local notation "tt" => X54.t
local notation "ww" => X54.w

theorem card_A : Nat.card A54 = 36 := by
  apply le_antisymm X54.field_bound
  rw [← X54.card_aut]
  exact (Nat.card_congr (PlaceStab.autField (X := X54.Y)).toEquiv).le

/-- The six roots of `(w³ + 1)(w³ − 8)` and their at most six Möbius permutations. -/
theorem exists_R : ∃ R : List ℂ, R.Nodup ∧ (∀ z, z ∈ R ↔ z ^ 3 = 8 ∨ z ^ 3 = -1) ∧
    3 ≤ R.length ∧ (OpusFour.Mobius.images R).ncard ≤ 6 := by
  obtain ⟨R, hRnd, hR, -, h3, himg⟩ := Lift.ncard_images_le_of_split X54.branchZ 19
    X54.branchZ_monic 2 3 8 [12, 14, 18] X54.branch_nodup (by rw [X54.branchZ_natDegree]; rfl)
    X54.branchZ_roots
  rw [X54.stab] at himg
  exact ⟨R, hRnd, fun z ↦ (hR z).symm.trans (X54.branch_root_iff z), h3, himg⟩

theorem ext_tw {σ τ : A54} (ht : σ tt = τ tt) (hw : σ ww = τ ww) : σ = τ := by
  have h : (σ : X54.L54 →ₐ[ℂ] X54.L54).comp (⊤ : IntermediateField ℂ X54.L54).val =
      (τ : X54.L54 →ₐ[ℂ] X54.L54).comp (⊤ : IntermediateField ℂ X54.L54).val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin (s := {ww, tt}) (hS := X54.adjoin_eq_top.symm)
    intro x hx
    rcases hx with rfl | rfl
    · exact hw
    · exact ht
  refine AlgEquiv.ext fun x ↦ ?_
  exact congrArg (fun φ : (⊤ : IntermediateField ℂ X54.L54) →ₐ[ℂ] X54.L54 ↦ φ ⟨x, trivial⟩) h

theorem mem_fixing_of_apply {σ : A54} {x : X54.L54} (h : σ x = x) : σ ∈ ℂ⟮x⟯.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  have hext : (σ : X54.L54 →ₐ[ℂ] X54.L54).comp ℂ⟮x⟯.val = ℂ⟮x⟯.val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin (hS := rfl)
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simpa using h
  intro z hz
  exact congrArg (fun φ : ℂ⟮x⟯ →ₐ[ℂ] X54.L54 ↦ φ ⟨z, hz⟩) hext

/-! ### The stabilizer of the ruling `w` -/

/-- Automorphisms preserving the ruling `w`. -/
def Stab : Subgroup A54 where
  carrier := {σ | ℂ⟮σ ww⟯ = ℂ⟮ww⟯}
  one_mem' := by simp
  mul_mem' {σ τ} hσ hτ := by
    change ℂ⟮(σ * τ) ww⟯ = ℂ⟮ww⟯
    change ℂ⟮σ ww⟯ = ℂ⟮ww⟯ at hσ
    change ℂ⟮τ ww⟯ = ℂ⟮ww⟯ at hτ
    rw [AlgEquiv.mul_apply, ← X54.adjoin_map_equiv, hτ, X54.adjoin_map_equiv, hσ]
  inv_mem' {σ} hσ := by
    change ℂ⟮σ⁻¹ ww⟯ = ℂ⟮ww⟯
    change ℂ⟮σ ww⟯ = ℂ⟮ww⟯ at hσ
    rw [← X54.adjoin_map_equiv, ← hσ, X54.adjoin_map_equiv, ← AlgEquiv.mul_apply,
      inv_mul_cancel, AlgEquiv.one_apply]
    exact hσ.symm

theorem mem_Stab {σ : A54} : σ ∈ Stab ↔ ℂ⟮σ ww⟯ = ℂ⟮ww⟯ := Iff.rfl

/-- The rulings are exchanged. -/
def Swap (σ : A54) : Prop := ℂ⟮σ tt⟯ = ℂ⟮ww⟯

theorem t_not_mem : tt ∉ ℂ⟮ww⟯ := X54.t_not_mem X54.transcendental_w X54.curve

/-- An automorphism mapping `w` into `ℂ(w)` preserves the ruling (finite order). -/
theorem stab_of_mem {σ : A54} (h : σ ww ∈ ℂ⟮ww⟯) : σ ∈ Stab := by
  have hle : ℂ⟮σ ww⟯ ≤ ℂ⟮ww⟯ := IntermediateField.adjoin_simple_le_iff.mpr h
  have hmap : ∀ x ∈ ℂ⟮ww⟯, σ x ∈ ℂ⟮ww⟯ := by
    intro x hx
    apply hle
    rw [← X54.adjoin_map_equiv]
    exact (IntermediateField.map_mem_map _ _).mpr hx
  have hpow : ∀ k : ℕ, ∀ x ∈ ℂ⟮ww⟯, (σ ^ k) x ∈ ℂ⟮ww⟯ := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ, AlgEquiv.mul_apply]
      exact ih _ (hmap x hx)
  have hinv : σ⁻¹ ww ∈ ℂ⟮ww⟯ := by
    have hσ : σ⁻¹ = σ ^ (orderOf σ - 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]
    rw [hσ]
    exact hpow _ _ (IntermediateField.mem_adjoin_simple_self ℂ ww)
  apply le_antisymm hle
  rw [IntermediateField.adjoin_simple_le_iff, ← X54.adjoin_map_equiv]
  have : ww = σ (σ⁻¹ ww) := by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hmem : σ (σ⁻¹ ww) ∈ (ℂ⟮ww⟯).map (σ : X54.L54 →ₐ[ℂ] X54.L54) :=
    (IntermediateField.map_mem_map _ _).mpr hinv
  rwa [← this] at hmem

theorem stab_of_mobAct (R : List ℂ) {σ : A54} (h : X54.MobAct ww X54.transcendental_w R σ) :
    σ ∈ Stab := by
  obtain ⟨a, b, c, d, -, hσ, -, -⟩ := h
  apply stab_of_mem
  rw [hσ]
  exact (X13ModelWork.SexticExtension.mem_range_ratFuncEmb_iff _ _).mp ⟨_, rfl⟩

theorem dich' (R : List ℂ) (hR : ∀ z, z ∈ R ↔ z ^ 3 = 8 ∨ z ^ 3 = -1) (σ : A54) :
    σ ∈ Stab ∨ Swap σ := by
  rcases X54.dich R hR σ with h | h
  · exact Or.inl (stab_of_mobAct R h)
  · exact Or.inr h

theorem not_stab_swap {σ : A54} (h1 : σ ∈ Stab) (h2 : Swap σ) : False := by
  apply t_not_mem
  have h : ℂ⟮σ tt⟯ = ℂ⟮σ ww⟯ := h2.trans h1.symm
  have h' := congrArg
    (fun E : IntermediateField ℂ X54.L54 ↦ E.map ((σ⁻¹ : A54) : X54.L54 →ₐ[ℂ] X54.L54)) h
  simp only [X54.adjoin_map_equiv, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at h'
  rw [← h']
  exact IntermediateField.mem_adjoin_simple_self ℂ tt

theorem swap_swap (R : List ℂ) (hR : ∀ z, z ∈ R ↔ z ^ 3 = 8 ∨ z ^ 3 = -1) {g h : A54}
    (hg : Swap g) (hh : Swap h) : h⁻¹ * g ∈ Stab := by
  have hρ : ℂ⟮(h⁻¹ * g) tt⟯ = ℂ⟮tt⟯ := by
    rw [AlgEquiv.mul_apply, ← X54.adjoin_map_equiv, hg, ← hh, X54.adjoin_map_equiv,
      ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  rcases dich' R hR (h⁻¹ * g) with hP | hS
  · exact hP
  · exfalso
    apply t_not_mem
    rw [← hS, hρ]
    exact IntermediateField.mem_adjoin_simple_self ℂ tt

theorem mobAct_of_stab (R : List ℂ) (hR : ∀ z, z ∈ R ↔ z ^ 3 = 8 ∨ z ^ 3 = -1) {σ : A54}
    (h : σ ∈ Stab) : X54.MobAct ww X54.transcendental_w R σ := by
  rcases X54.dich R hR σ with h' | h'
  · exact h'
  · exact (not_stab_swap h h').elim

open Paper60.OpusFour.Mobius in
/-- `X54.card_mobius_le` with the size of the fixing group kept. -/
theorem card_mobAct_le (R : List ℂ) (hR : R.Nodup) (h3 : 3 ≤ R.length) :
    Nat.card {σ : A54 // X54.MobAct ww X54.transcendental_w R σ} ≤
      (images R).ncard * Nat.card ℂ⟮ww⟯.fixingSubgroup := by
  classical
  obtain ⟨z₁, z₂, z₃, rest, rfl⟩ : ∃ z₁ z₂ z₃ rest, R = z₁ :: z₂ :: z₃ :: rest := by
    rcases R with _ | ⟨z₁, _ | ⟨z₂, _ | ⟨z₃, rest⟩⟩⟩ <;> simp at h3 ⊢
  have hzR : ∀ i : Fin 3, ![z₁, z₂, z₃] i ∈ z₁ :: z₂ :: z₃ :: rest := by
    intro i; fin_cases i <;> simp
  have hzi : Function.Injective ![z₁, z₂, z₃] := by
    clear h3
    simp only [List.nodup_cons, List.mem_cons, not_or] at hR
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  let G := {σ : A54 // X54.MobAct ww X54.transcendental_w (z₁ :: z₂ :: z₃ :: rest) σ}
  have hmob : ∀ σ : G, ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      σ.1 ww = X13ModelWork.SexticExtension.ratFuncEmb ww X54.transcendental_w
        (RatFunc.mobiusOf a b c d) ∧
      (∀ z ∈ z₁ :: z₂ :: z₃ :: rest, c * z + d ≠ 0) ∧
      (∀ z ∈ z₁ :: z₂ :: z₃ :: rest, mob a b c d z ∈ z₁ :: z₂ :: z₃ :: rest) := fun σ ↦ σ.2
  choose a b c d hdet hσ hfin hmaps using hmob
  let mo : G → MobOn (z₁ :: z₂ :: z₃ :: rest) := fun σ ↦
    ⟨a σ, b σ, c σ, d σ, hdet σ, hfin σ, hmaps σ⟩
  let Φ : G → images (z₁ :: z₂ :: z₃ :: rest) := fun σ ↦
    ⟨(z₁ :: z₂ :: z₃ :: rest).map (mob (a σ) (b σ) (c σ) (d σ)), mo σ, rfl⟩
  have hfib : ∀ σ τ, Φ σ = Φ τ → σ.1 ww = τ.1 ww := by
    intro σ τ h
    have hl := congrArg Subtype.val h
    simp only [Φ, List.map_inj_left] at hl
    rw [hσ σ, hσ τ, Branch.mobiusOf_eq_of_three (hdet σ) (hdet τ) _ hzi
      (fun i ↦ (mo σ).fin _ (hzR i)) (fun i ↦ (mo τ).fin _ (hzR i)) (fun i ↦ hl _ (hzR i))]
  have hfixσ : ∀ σ τ : A54, σ ww = τ ww → τ⁻¹ * σ ∈ ℂ⟮ww⟯.fixingSubgroup := by
    intro σ τ h
    apply mem_fixing_of_apply
    rw [AlgEquiv.mul_apply, h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  by_cases hG : IsEmpty G
  · rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  rw [not_isEmpty_iff] at hG
  let rep : images (z₁ :: z₂ :: z₃ :: rest) → G := Function.invFun Φ
  have hrep : ∀ σ, Φ (rep (Φ σ)) = Φ σ := fun σ ↦ Function.invFun_eq ⟨σ, rfl⟩
  let κ : G → images (z₁ :: z₂ :: z₃ :: rest) × ℂ⟮ww⟯.fixingSubgroup := fun σ ↦
    (Φ σ, ⟨(rep (Φ σ)).1⁻¹ * σ.1, hfixσ σ.1 (rep (Φ σ)).1 (hfib _ _ (hrep σ)).symm⟩)
  have hκ : Function.Injective κ := by
    intro σ σ' h
    simp only [κ, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Subtype.ext (mul_left_cancel h2)
  have : Finite (images (z₁ :: z₂ :: z₃ :: rest)) := (Branch.images_finite _ hR).to_subtype
  calc Nat.card G ≤ Nat.card (images (z₁ :: z₂ :: z₃ :: rest) × ℂ⟮ww⟯.fixingSubgroup) :=
        Nat.card_le_card_of_injective κ hκ
    _ = (images (z₁ :: z₂ :: z₃ :: rest)).ncard * Nat.card ℂ⟮ww⟯.fixingSubgroup := by
        rw [Nat.card_prod]
        rfl

/-- **The counts**: `|Stab| = 18`, exactly three automorphisms fix `ℂ(w)`, and some automorphism
exchanges the rulings. -/
theorem counts : Nat.card Stab = 18 ∧ Nat.card ℂ⟮ww⟯.fixingSubgroup = 3 ∧ ∃ ρ : A54, Swap ρ := by
  obtain ⟨R, hRnd, hR, h3, himg⟩ := exists_R
  have htwo := X54.card_le_two_mul (G := A54) (· ∈ Stab) Swap (dich' R hR)
    (fun g h hg hh ↦ swap_swap R hR hg hh)
  rw [card_A] at htwo
  have hfix3 : Nat.card ℂ⟮ww⟯.fixingSubgroup ≤ 3 :=
    X54.fixing_le X54.transcendental_w X54.curve X54.adjoin_eq_top
  have hstab : Nat.card {σ : A54 // σ ∈ Stab} ≤ 6 * Nat.card ℂ⟮ww⟯.fixingSubgroup := by
    calc Nat.card {σ : A54 // σ ∈ Stab}
        ≤ Nat.card {σ : A54 // X54.MobAct ww X54.transcendental_w R σ} :=
          Nat.card_le_card_of_injective (fun σ ↦ ⟨σ.1, mobAct_of_stab R hR σ.2⟩) (by
            intro σ τ h
            apply Subtype.ext
            exact congrArg (fun x ↦ x.1) h)
      _ ≤ (OpusFour.Mobius.images R).ncard * Nat.card ℂ⟮ww⟯.fixingSubgroup :=
          card_mobAct_le R hRnd h3
      _ ≤ 6 * Nat.card ℂ⟮ww⟯.fixingSubgroup := Nat.mul_le_mul_right _ himg
  have hS : Nat.card Stab = Nat.card {σ : A54 // σ ∈ Stab} := rfl
  refine ⟨by omega, by omega, ?_⟩
  by_contra hno
  push Not at hno
  have hall : ∀ σ : A54, σ ∈ Stab := fun σ ↦ (dich' R hR σ).resolve_right (hno σ)
  have : Nat.card {σ : A54 // σ ∈ Stab} = 36 := by
    rw [← card_A]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv hall)
  omega

/-! ### The subgroup `T` -/

theorem cube_root {x : X54.L54} (h : x ^ 3 = 1) : ∃ c : ℂ, c ^ 3 = 1 ∧ x = ι c := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (X ^ 2 + X + 1 : ℂ[X])
    (by
      have : (X ^ 2 + X + 1 : ℂ[X]).degree = 2 := by compute_degree!
      rw [this]; decide)
  have hζ' : ζ ^ 2 + ζ + 1 = 0 := by simpa using hζ
  have hfac : (x - 1) * ((x - ι ζ) * (x - ι (-1 - ζ))) = 0 := by
    have e : (x - 1) * ((x - ι ζ) * (x - ι (-1 - ζ))) = x ^ 3 - 1 - (x - 1) * ι (ζ ^ 2 + ζ + 1) := by
      simp only [map_sub, map_neg, map_one, map_add, map_pow]
      ring
    rw [e, h, hζ', map_zero]
    ring
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact ⟨1, by norm_num, by rw [map_one]; exact sub_eq_zero.mp h1⟩
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact ⟨ζ, by linear_combination (ζ - 1) * hζ', sub_eq_zero.mp h2⟩
  · exact ⟨-1 - ζ, by linear_combination (-ζ - 2) * hζ', sub_eq_zero.mp h2⟩

theorem w_ne_zero : ww ≠ 0 := fun h ↦ X54.transcendental_w (by rw [h]; exact isAlgebraic_zero)

theorem transcendental_t : Transcendental ℂ tt :=
  X13ModelWork.SexticExtension.transcendental_of_notMem_range fun ⟨c, hc⟩ ↦
    t_not_mem (hc ▸ IntermediateField.algebraMap_mem _ c)

theorem t_cube_eq : tt ^ 3 = -(ww ^ 3 + 1) / (ww ^ 3 - 8) := by
  rw [eq_div_iff (X54.cube_sub_eight_ne X54.transcendental_w)]
  linear_combination X54.curve

theorem w_cube_eq : ww ^ 3 * (tt ^ 3 + 1) = 8 * tt ^ 3 - 1 := by
  linear_combination X54.curve

/-- The automorphisms fixing `w³`. -/
def T : Subgroup A54 where
  carrier := {σ | σ (ww ^ 3) = ww ^ 3}
  one_mem' := rfl
  mul_mem' {σ τ} hσ hτ := by
    change (σ * τ) (ww ^ 3) = ww ^ 3
    change σ (ww ^ 3) = ww ^ 3 at hσ
    change τ (ww ^ 3) = ww ^ 3 at hτ
    rw [AlgEquiv.mul_apply, hτ, hσ]
  inv_mem' {σ} hσ := by
    change σ⁻¹ (ww ^ 3) = ww ^ 3
    change σ (ww ^ 3) = ww ^ 3 at hσ
    conv_lhs => rw [← hσ]
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem mem_T {σ : A54} : σ ∈ T ↔ σ (ww ^ 3) = ww ^ 3 := Iff.rfl

theorem T_apply {σ : A54} (hσ : σ ∈ T) :
    ∃ α β : ℂ, α ^ 3 = 1 ∧ β ^ 3 = 1 ∧ σ tt = ι α * tt ∧ σ ww = ι β * ww := by
  rw [mem_T] at hσ
  have ht3 : σ (tt ^ 3) = tt ^ 3 := by
    rw [t_cube_eq, map_div₀, map_neg, map_add, map_sub, hσ, map_one, map_ofNat]
  have hw0 := w_ne_zero
  have ht0 := X54.t_ne_zero
  obtain ⟨β, hβ, hβe⟩ := cube_root (x := σ ww / ww) (by
    rw [div_pow, ← map_pow, hσ, div_self (pow_ne_zero 3 hw0)])
  obtain ⟨α, hα, hαe⟩ := cube_root (x := σ tt / tt) (by
    rw [div_pow, ← map_pow, ht3, div_self (pow_ne_zero 3 ht0)])
  refine ⟨α, β, hα, hβ, ?_, ?_⟩
  · rw [← hαe, div_mul_cancel₀ _ ht0]
  · rw [← hβe, div_mul_cancel₀ _ hw0]

theorem T_cube {σ : A54} (hσ : σ ∈ T) : σ ^ 3 = 1 := by
  obtain ⟨α, β, hα, hβ, ht, hw⟩ := T_apply hσ
  apply ext_tw
  · simp only [pow_succ, pow_zero, one_mul, AlgEquiv.mul_apply, AlgEquiv.one_apply, ht,
      map_mul, AlgEquiv.commutes]
    rw [show ι α * (ι α * (ι α * tt)) = ι (α ^ 3) * tt by simp only [map_pow]; ring, hα, map_one,
      one_mul]
  · simp only [pow_succ, pow_zero, one_mul, AlgEquiv.mul_apply, AlgEquiv.one_apply, hw,
      map_mul, AlgEquiv.commutes]
    rw [show ι β * (ι β * (ι β * ww)) = ι (β ^ 3) * ww by simp only [map_pow]; ring, hβ, map_one,
      one_mul]

theorem fixW_le_T : ℂ⟮ww⟯.fixingSubgroup ≤ T := by
  intro σ hσ
  rw [mem_T, map_pow, (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ ww
    (IntermediateField.mem_adjoin_simple_self ℂ ww)]

theorem fixT_le_T : ℂ⟮tt⟯.fixingSubgroup ≤ T := by
  intro σ hσ
  have ht : σ tt = tt := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ tt
    (IntermediateField.mem_adjoin_simple_self ℂ tt)
  have h1 : tt ^ 3 + 1 ≠ 0 := X54.cube_add_one_ne transcendental_t
  have e := congrArg σ w_cube_eq
  simp only [map_mul, map_add, map_sub, map_pow, ht, map_one, map_ofNat] at e
  rw [mem_T, map_pow]
  apply mul_right_cancel₀ h1
  rw [e, w_cube_eq]

theorem T_le_Stab : T ≤ Stab := by
  intro σ hσ
  obtain ⟨α, β, -, -, -, hw⟩ := T_apply hσ
  apply stab_of_mem
  rw [hw]
  exact mul_mem (IntermediateField.algebraMap_mem _ β) (IntermediateField.mem_adjoin_simple_self ℂ ww)

theorem card_T : Nat.card T = 9 := by
  obtain ⟨-, hfix, ρ, hρ⟩ := counts
  -- conjugation by `ρ` maps the automorphisms fixing `ℂ(w)` to automorphisms fixing `ℂ(t)`
  have hconj : ∀ σ ∈ ℂ⟮ww⟯.fixingSubgroup, ρ⁻¹ * σ * ρ ∈ ℂ⟮tt⟯.fixingSubgroup := by
    intro σ hσ
    apply mem_fixing_of_apply
    have hρt : ρ tt ∈ ℂ⟮ww⟯ := by
      rw [← hρ]; exact IntermediateField.mem_adjoin_simple_self ℂ _
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ hρt, ← AlgEquiv.mul_apply,
      inv_mul_cancel, AlgEquiv.one_apply]
  have hfixT : 3 ≤ Nat.card ℂ⟮tt⟯.fixingSubgroup := by
    rw [← hfix]
    exact Nat.card_le_card_of_injective
      (fun σ : ℂ⟮ww⟯.fixingSubgroup ↦ (⟨ρ⁻¹ * σ * ρ, hconj σ σ.2⟩ : ℂ⟮tt⟯.fixingSubgroup))
      (by
        intro σ τ h
        apply Subtype.ext
        have := congrArg (fun x : ℂ⟮tt⟯.fixingSubgroup ↦ x.1) h
        simpa using this)
  have hinter : ∀ σ, σ ∈ ℂ⟮ww⟯.fixingSubgroup → σ ∈ ℂ⟮tt⟯.fixingSubgroup → σ = 1 := by
    intro σ h1 h2
    apply ext_tw
    · simpa using (IntermediateField.mem_fixingSubgroup_iff _ _).mp h2 tt
        (IntermediateField.mem_adjoin_simple_self ℂ tt)
    · simpa using (IntermediateField.mem_fixingSubgroup_iff _ _).mp h1 ww
        (IntermediateField.mem_adjoin_simple_self ℂ ww)
  have hge : 9 ≤ Nat.card T := by
    calc 9 ≤ Nat.card ℂ⟮ww⟯.fixingSubgroup * Nat.card ℂ⟮tt⟯.fixingSubgroup := by
          rw [hfix]; omega
      _ = Nat.card (ℂ⟮ww⟯.fixingSubgroup × ℂ⟮tt⟯.fixingSubgroup) := Nat.card_prod _ _ |>.symm
      _ ≤ Nat.card T := Nat.card_le_card_of_injective
          (fun p ↦ (⟨p.1.1 * p.2.1, T.mul_mem (fixW_le_T p.1.2) (fixT_le_T p.2.2)⟩ : T)) (by
            rintro ⟨a, b⟩ ⟨a', b'⟩ h
            have h' : a.1 * b.1 = a'.1 * b'.1 := congrArg (fun x : T ↦ x.1) h
            have hx : a'.1⁻¹ * a.1 = b'.1 * b.1⁻¹ := by
              rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h', mul_assoc, mul_inv_cancel, mul_one]
            have h1 : a'.1⁻¹ * a.1 ∈ ℂ⟮ww⟯.fixingSubgroup := mul_mem (inv_mem a'.2) a.2
            have h2 : a'.1⁻¹ * a.1 ∈ ℂ⟮tt⟯.fixingSubgroup := hx ▸ mul_mem b'.2 (inv_mem b.2)
            have he := hinter _ h1 h2
            have ha : a = a' := Subtype.ext (by
              rw [inv_mul_eq_one] at he; exact he.symm)
            subst ha
            have hb : b = b' := Subtype.ext (mul_left_cancel h')
            rw [hb])
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 T := by
    rw [IsPGroup.iff_orderOf]
    intro g
    have hg : g ^ 3 = 1 := Subtype.ext (by simpa using T_cube g.2)
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hg) with h | h
    · exact ⟨0, by rw [h, pow_zero]⟩
    · exact ⟨1, by rw [h, pow_one]⟩
  have hdvd : Nat.card T ∣ 36 := card_A ▸ Subgroup.card_subgroup_dvd_card T
  have hle := Group.card_le_of_pgroup hp hdvd (by norm_num)
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp hp
  have hk' : 3 ^ k ∣ 36 := hk ▸ hdvd
  have : k ≤ 2 := by
    by_contra h
    have := Nat.dvd_trans (pow_dvd_pow 3 (show 3 ≤ k by omega)) hk'
    norm_num at this
  have : 3 ^ k ≤ 9 := by
    calc 3 ^ k ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) this
      _ = 9 := by norm_num
  omega

theorem sq_mem_Stab (g : A54) : g ^ 2 ∈ Stab := by
  obtain ⟨R, -, hR, -, -⟩ := exists_R
  by_cases hg : g ∈ Stab
  · exact Stab.pow_mem hg 2
  · have h1 := (dich' R hR g).resolve_left hg
    have h2 := (dich' R hR g⁻¹).resolve_left (fun h ↦ hg (by simpa using Stab.inv_mem h))
    have := swap_swap R hR h1 h2
    rwa [inv_inv, ← sq] at this

/-- **Every element of order dividing `3` lies in `T`.** -/
theorem mem_T_of_cube {g : A54} (hg : g ^ 3 = 1) : g ∈ T := by
  have hg4 : g = (g ^ 2) ^ 2 := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, hg, one_mul]
  have hgS : g ∈ Stab := by rw [hg4]; exact sq_mem_Stab _
  have hidx : (T.subgroupOf Stab).index = 2 := by
    have h := (T.subgroupOf Stab).index_mul_card
    have hc : Nat.card (T.subgroupOf Stab) = 9 := by
      rw [← card_T]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe T_le_Stab).toEquiv
    rw [hc, counts.1] at h
    omega
  have h2 : (⟨g, hgS⟩ : Stab) ^ 2 ∈ T.subgroupOf Stab := Subgroup.sq_mem_of_index_two hidx _
  have h2' : g ^ 2 ∈ T := h2
  rw [hg4]
  exact T.pow_mem h2' 2

instance T_normal : T.Normal :=
  ⟨fun n hn g ↦ mem_T_of_cube (by rw [conj_pow, T_cube hn, mul_one, mul_inv_cancel])⟩

theorem fix_zpowers {τ : A54} {x : X54.L54} (h : τ x = x) : ∀ σ ∈ Subgroup.zpowers τ, σ x = x := by
  have hle : Subgroup.zpowers τ ≤ MulAction.stabilizer A54 x :=
    Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr h)
  intro σ hσ
  exact MulAction.mem_stabilizer_iff.mp (hle hσ)

/-- **A normal subgroup of order `3` of `T` fixes `w/t` or `tw`.** -/
theorem line_cases (ℓ : Subgroup A54) [hn : ℓ.Normal] (hℓT : ℓ ≤ T) (hℓ : Nat.card ℓ = 3) :
    (∀ σ ∈ ℓ, σ (ww / tt) = ww / tt) ∨ (∀ σ ∈ ℓ, σ (tt * ww) = tt * ww) := by
  have hne : ℓ ≠ ⊥ := by
    intro hb; rw [hb, Subgroup.card_bot] at hℓ; norm_num at hℓ
  obtain ⟨⟨τ, hτ⟩, hτ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hτ1' : τ ≠ 1 := fun h ↦ hτ1 (Subtype.ext h)
  have hℓz : ℓ = Subgroup.zpowers τ := Group.eq_zpowers_of_card_three hℓ hτ hτ1'
  obtain ⟨α, β, hα, hβ, hαt, hβw⟩ := T_apply (hℓT hτ)
  obtain ⟨-, -, ρ, hρ⟩ := counts
  have hβ1 : β ≠ 1 := by
    intro h1
    rw [h1, map_one, one_mul] at hβw
    have hfix := mem_fixing_of_apply hβw
    have hρt : ρ tt ∈ ℂ⟮ww⟯ := by
      rw [← hρ]; exact IntermediateField.mem_adjoin_simple_self ℂ _
    have hσ : ρ⁻¹ * τ * ρ ∈ ℓ := by simpa using hn.conj_mem τ hτ ρ⁻¹
    rw [hℓz] at hσ
    have h1 : (ρ⁻¹ * τ * ρ) tt = tt := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix _ hρt, ← AlgEquiv.mul_apply,
        inv_mul_cancel, AlgEquiv.one_apply]
    have h2 : (ρ⁻¹ * τ * ρ) ww = ww := fix_zpowers hβw _ hσ
    have h3 : ρ⁻¹ * τ * ρ = 1 := ext_tw (by simpa using h1) (by simpa using h2)
    apply hτ1'
    have := congrArg (fun x ↦ ρ * x * ρ⁻¹) h3
    simpa [mul_assoc] using this
  have hα1 : α ≠ 1 := by
    intro h1
    rw [h1, map_one, one_mul] at hαt
    have hfix := mem_fixing_of_apply hαt
    have hσ : ρ * τ * ρ⁻¹ ∈ ℓ := hn.conj_mem τ hτ ρ
    rw [hℓz] at hσ
    have hwmem : ww ∈ (ℂ⟮tt⟯).map (ρ : X54.L54 →ₐ[ℂ] X54.L54) := by
      rw [X54.adjoin_map_equiv, hρ]; exact IntermediateField.mem_adjoin_simple_self ℂ _
    obtain ⟨y, hy, hyw⟩ := (IntermediateField.mem_map _).mp hwmem
    have h1 : (ρ * τ * ρ⁻¹) ww = ww := by
      rw [← hyw]
      change ρ (τ (ρ⁻¹ (ρ y))) = ρ y
      rw [← AlgEquiv.mul_apply ρ⁻¹, inv_mul_cancel, AlgEquiv.one_apply,
        (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix _ hy]
    have h2 : (ρ * τ * ρ⁻¹) tt = tt := fix_zpowers hαt _ hσ
    have h3 : ρ * τ * ρ⁻¹ = 1 := ext_tw (by simpa using h2) (by simpa using h1)
    apply hτ1'
    have := congrArg (fun x ↦ ρ⁻¹ * x * ρ) h3
    simpa [mul_assoc] using this
  have hαq : α ^ 2 + α + 1 = 0 := by
    have : (α - 1) * (α ^ 2 + α + 1) = 0 := by linear_combination hα
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hα1)
  have hβq : β ^ 2 + β + 1 = 0 := by
    have : (β - 1) * (β ^ 2 + β + 1) = 0 := by linear_combination hβ
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hβ1)
  have hcases : (α - β) * (α + β + 1) = 0 := by linear_combination hαq - hβq
  have ht0 := X54.t_ne_zero
  rw [hℓz]
  rcases mul_eq_zero.mp hcases with h | h
  · left
    have hab : α = β := sub_eq_zero.mp h
    apply fix_zpowers
    have hβ0 : ι β ≠ 0 := by
      rw [_root_.map_ne_zero]; rintro rfl; norm_num at hβ
    rw [map_div₀, hαt, hβw, hab]
    field_simp
  · right
    have hab : α * β = 1 := by linear_combination α * h - hαq
    apply fix_zpowers
    rw [map_mul, hαt, hβw]
    rw [show ι α * tt * (ι β * ww) = ι (α * β) * (tt * ww) by rw [map_mul]; ring, hab, map_one,
      one_mul]

end

end Paper60.OpusBases.T1R27
