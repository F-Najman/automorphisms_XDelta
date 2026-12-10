import Mathlib

/-! # Stage LocalCharacterCount (parent C02): Lemma 6.2, local and local-to-global counts

See `HANDOFF.md` for the statement, the hypotheses and the audit. -/

set_option linter.unusedSectionVars false

namespace Paper60.CMBridgeWork.LocalCharacterCount

noncomputable section

/-! ## 1. Characters of a finite abelian group with prescribed pullback -/

instance hasEnoughRootsOfUnity_exponent (G : Type*) [CommGroup G] [Finite G] :
    HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  infer_instance

theorem card_fiber_eq_card_ker {A B : Type*} [Group A] [Group B] (f : A →* B) {b : B} {a₀ : A}
    (h : f a₀ = b) : Nat.card {a // f a = b} = Nat.card f.ker :=
  Nat.card_congr
    { toFun := fun a ↦ ⟨a.1 * a₀⁻¹, by simp [MonoidHom.mem_ker, a.2, h]⟩
      invFun := fun k ↦ ⟨k.1 * a₀, by simp [MonoidHom.mem_ker.mp k.2, h]⟩
      left_inv := fun a ↦ by ext; simp
      right_inv := fun k ↦ by ext; simp }

variable {G K : Type*} [CommGroup G] [Finite G] [Group K]

/-- The character of `range j` induced by `ψ` when `ker j ≤ ker ψ`. -/
def descend (j : K →* G) (ψ : K →* ℂˣ) (h : j.ker ≤ ψ.ker) : j.range →* ℂˣ :=
  (QuotientGroup.lift j.ker ψ h).comp (QuotientGroup.quotientKerEquivRange j).symm.toMonoidHom

theorem descend_apply (j : K →* G) (ψ : K →* ℂˣ) (h : j.ker ≤ ψ.ker) (k : K) :
    descend j ψ h ⟨j k, k, rfl⟩ = ψ k := by
  have : (QuotientGroup.quotientKerEquivRange j).symm ⟨j k, k, rfl⟩ = (k : K ⧸ j.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp only [descend, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this]
  rfl

theorem comp_eq_iff_domRestrict (j : K →* G) (ψ : K →* ℂˣ) (h : j.ker ≤ ψ.ker) (χ : G →* ℂˣ) :
    χ.comp j = ψ ↔ MonoidHom.domRestrictHom j.range ℂˣ χ = descend j ψ h := by
  constructor
  · rintro rfl
    ext ⟨_, k, rfl⟩
    simp [descend_apply]
  · intro H
    ext k
    have := congrArg (fun φ : j.range →* ℂˣ ↦ (φ ⟨j k, k, rfl⟩ : ℂ)) H
    simpa [descend_apply] using this

open Classical in
/-- **Restriction count.** The characters `χ : G → ℂˣ` with `χ ∘ j = ψ` number
`|G| / |j(K)|` if `ψ` is trivial on `ker j`, and none otherwise. -/
theorem card_comp_eq (j : K →* G) (ψ : K →* ℂˣ) :
    Nat.card {χ : G →* ℂˣ // χ.comp j = ψ} =
      if j.ker ≤ ψ.ker then Nat.card G / Nat.card j.range else 0 := by
  split_ifs with h
  · obtain ⟨χ₀, hχ₀⟩ := MonoidHom.domRestrict_surjective ℂ j.range (descend j ψ h)
    rw [Nat.card_congr (Equiv.subtypeEquivRight (comp_eq_iff_domRestrict j ψ h)),
      card_fiber_eq_card_ker _ hχ₀, CommGroup.card_domRestrictHom_ker ℂ j.range,
      j.range.card_eq_card_quotient_mul_card_subgroup, Nat.mul_div_cancel _ Nat.card_pos]
  · rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨χ, hχ⟩ ↦ h fun k hk ↦ ?_⟩
    rw [MonoidHom.mem_ker] at hk ⊢
    rw [← hχ, MonoidHom.comp_apply, hk, map_one]

/-! ## 2. Characters trivial on a subgroup `U` with prescribed pullback -/

/-- Characters of `G` trivial on `U` whose pullback along `j` is `ψ`. -/
def levelSet (j : K →* G) (ψ : K →* ℂˣ) (U : Subgroup G) : Set (G →* ℂˣ) :=
  {χ | χ.comp j = ψ ∧ U ≤ χ.ker}

open Classical in
/-- `#(G/U) / #(image of K in G/U)` if `ψ` is trivial on the kernel of `K → G/U`, else `0`. -/
def rCount (j : K →* G) (ψ : K →* ℂˣ) (U : Subgroup G) : ℕ :=
  if ((QuotientGroup.mk' U).comp j).ker ≤ ψ.ker then
    Nat.card (G ⧸ U) / Nat.card ((QuotientGroup.mk' U).comp j).range else 0

open Classical in
theorem ncard_levelSet (j : K →* G) (ψ : K →* ℂˣ) (U : Subgroup G) :
    (levelSet j ψ U).ncard = rCount j ψ U := by
  rw [rCount, ← card_comp_eq, ← Nat.card_coe_set_eq]
  symm
  exact Nat.card_congr
    { toFun := fun χ ↦ ⟨χ.1.comp (QuotientGroup.mk' U), by
        refine ⟨by rw [MonoidHom.comp_assoc]; exact χ.2, fun u hu ↦ ?_⟩
        simp [MonoidHom.mem_ker, (QuotientGroup.eq_one_iff u).mpr hu]⟩
      invFun := fun χ ↦ ⟨QuotientGroup.lift U χ.1 (show _ ∧ _ from χ.2).2, by
        ext k; exact congrArg (fun φ : K →* ℂˣ ↦ (φ k : ℂ)) (show _ ∧ _ from χ.2).1⟩
      left_inv := fun χ ↦ by ext x; rfl
      right_inv := fun χ ↦ by ext x; rfl }

theorem levelSet_finite (j : K →* G) (ψ : K →* ℂˣ) (U : Subgroup G) :
    (levelSet j ψ U).Finite := Set.toFinite (levelSet j ψ U)

/-! ## 3. Local data of Lemma 6.2

These definitions are verbatim copies of those in `CMBridgeWork.DimensionBridge` (manuscript
lines 401–416). A local ideal of `O_{F,p}` is encoded by `(x, y) : ℕ × ℕ`: `𝔭^x 𝔭̄^y` if `p`
splits, `p^x` if `p` is inert, `𝔭^x` if `p` ramifies (with `y = 0` in the last two cases). -/

/-- Splitting type of a prime in `F = ℚ(√-D)`. -/
inductive LocalSplit
  | split
  | inert
  | ram
  deriving DecidableEq

/-- `v_p` of the norm of a local ideal. -/
def normExp : LocalSplit → ℕ × ℕ → ℕ
  | .split, g => g.1 + g.2
  | .inert, g => 2 * g.1
  | .ram, g => g.1

/-- `v` with `𝔤 ∩ ℤ_p = p^v ℤ_p`. -/
def vExp : LocalSplit → ℕ × ℕ → ℕ
  | .split, g => max g.1 g.2
  | .inert, g => g.1
  | .ram, g => (g.1 + 1) / 2

/-- `#(O_{F,p}^× / U(𝔤))`, as displayed in the manuscript. -/
def unitIndex (p : ℕ) : LocalSplit → ℕ × ℕ → ℕ
  | .split, g => Nat.totient (p ^ g.1) * Nat.totient (p ^ g.2)
  | .inert, g => if g.1 = 0 then 1 else p ^ (2 * g.1) - p ^ (2 * g.1 - 2)
  | .ram, g => if g.1 = 0 then 1 else p ^ g.1 - p ^ (g.1 - 1)

/-- `r(𝔤) = #(O_{F,p}^×/U(𝔤)) / φ(p^v)` if `s ≤ v`, and `0` otherwise. -/
def rLocal (p : ℕ) (t : LocalSplit) (s : ℕ) (g : ℕ × ℕ) : ℕ :=
  if s ≤ vExp t g then unitIndex p t g / Nat.totient (p ^ vExp t g) else 0

/-- `e_p(𝔣_p) = ∑_{𝔤 ∣ 𝔣_p, 𝔣_p 𝔤⁻¹ square-free} μ(𝔣_p 𝔤⁻¹) r(𝔤)`. -/
def eLocal (p : ℕ) (t : LocalSplit) (s : ℕ) (f : ℕ × ℕ) : ℤ :=
  ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range (if t = .split then 2 else 1),
    if a ≤ f.1 ∧ b ≤ f.2 then (-1) ^ (a + b) * (rLocal p t s (f.1 - a, f.2 - b) : ℤ) else 0

/-! ## 4. Conductor-graded count: inclusion–exclusion over the unit filtration -/

/-- `g` encodes an ideal of `O_{F,p}` (second coordinate zero unless `p` splits). -/
def IsLocalIdeal (t : LocalSplit) (g : ℕ × ℕ) : Prop := t = .split ∨ g.2 = 0

/-- `χ` has conductor exactly `𝔣` for the filtration `𝔤 ↦ U(𝔤)`: it is trivial on `U(𝔣)` and on
no `U(𝔤)` with `𝔤 ∣ 𝔣`, `𝔤 ≠ 𝔣`. -/
def HasConductor (t : LocalSplit) (U : ℕ × ℕ → Subgroup G) (χ : G →* ℂˣ) (f : ℕ × ℕ) : Prop :=
  U f ≤ χ.ker ∧ ∀ g, IsLocalIdeal t g → g ≤ f → g ≠ f → ¬ U g ≤ χ.ker

/-- Characters of conductor exactly `𝔣` whose pullback along `j` is `ψ`. -/
def exactSet (j : K →* G) (ψ : K →* ℂˣ) (t : LocalSplit) (U : ℕ × ℕ → Subgroup G)
    (f : ℕ × ℕ) : Set (G →* ℂˣ) :=
  {χ | χ.comp j = ψ ∧ HasConductor t U χ f}

theorem ncard_sdiff_union {α : Type*} [Finite α] {X Y Z : Set α} (hY : Y ⊆ X) (hZ : Z ⊆ X) :
    ((X \ (Y ∪ Z)).ncard : ℤ) = X.ncard - Y.ncard - Z.ncard + (Y ∩ Z).ncard := by
  have h1 := Set.ncard_sdiff (Set.union_subset hY hZ) (Set.toFinite _)
  have h2 := Set.ncard_union_add_ncard_inter Y Z
  have h3 := Set.ncard_le_ncard (Set.union_subset hY hZ) (Set.toFinite _)
  rw [h1, Nat.cast_sub h3]
  omega

section Exact

variable (j : K →* G) (ψ : K →* ℂˣ) (t : LocalSplit) (U : ℕ × ℕ → Subgroup G)

theorem exactSet_eq (hanti : ∀ g g' : ℕ × ℕ, g ≤ g' → U g' ≤ U g) (f : ℕ × ℕ)
    (hf : IsLocalIdeal t f) :
    exactSet j ψ t U f = levelSet j ψ (U f) \
      ({χ | 1 ≤ f.1 ∧ χ ∈ levelSet j ψ (U (f.1 - 1, f.2))} ∪
        {χ | t = .split ∧ 1 ≤ f.2 ∧ χ ∈ levelSet j ψ (U (f.1, f.2 - 1))}) := by
  ext χ
  simp only [exactSet, HasConductor, levelSet, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hj, hU, hmin⟩
    refine ⟨⟨hj, hU⟩, ?_⟩
    rintro (⟨h1, -, hle⟩ | ⟨ht, h2, -, hle⟩)
    · refine hmin (f.1 - 1, f.2) (hf.imp id id) ?_ ?_ hle
      · exact Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩
      · intro h; have := congrArg Prod.fst h; simp at this; omega
    · refine hmin (f.1, f.2 - 1) (Or.inl ht) ?_ ?_ hle
      · exact Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩
      · intro h; have := congrArg Prod.snd h; simp at this; omega
  · rintro ⟨⟨hj, hU⟩, hno⟩
    refine ⟨hj, hU, fun g hg hgf hne hle ↦ hno ?_⟩
    obtain ⟨hg1, hg2⟩ := Prod.mk_le_mk.mp hgf
    by_cases h1 : g.1 < f.1
    · refine Or.inl ⟨by omega, hj, le_trans (hanti g _ ?_) hle⟩
      exact Prod.mk_le_mk.mpr ⟨by omega, hg2⟩
    · have h2 : g.2 < f.2 := by
        rcases lt_or_eq_of_le hg2 with h | h
        · exact h
        · exact absurd (Prod.ext (by omega) h) hne
      have ht : t = .split := hf.resolve_right (by omega)
      refine Or.inr ⟨ht, by omega, hj, le_trans (hanti g _ ?_) hle⟩
      exact Prod.mk_le_mk.mpr ⟨hg1, by omega⟩

/-- **Conductor-graded count.** The number of characters of conductor exactly `𝔣` with
pullback `ψ` is the Möbius inclusion–exclusion of the counts of characters trivial on `U(𝔤)`,
over `𝔤 ∣ 𝔣` with `𝔣 𝔤⁻¹` square-free. -/
theorem ncard_exactSet (hanti : ∀ g g' : ℕ × ℕ, g ≤ g' → U g' ≤ U g)
    (hsup : t = .split → ∀ a b, U (a, b + 1) ⊔ U (a + 1, b) = U (a, b))
    (f : ℕ × ℕ) (hf : IsLocalIdeal t f) :
    ((exactSet j ψ t U f).ncard : ℤ) =
      ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range (if t = .split then 2 else 1),
        if a ≤ f.1 ∧ b ≤ f.2 then
          (-1) ^ (a + b) * ((levelSet j ψ (U (f.1 - a, f.2 - b))).ncard : ℤ) else 0 := by
  have hsub : ∀ g, g ≤ f → levelSet j ψ (U g) ⊆ levelSet j ψ (U f) :=
    fun g hg χ hχ ↦ ⟨hχ.1, le_trans (hanti g f hg) hχ.2⟩
  rw [exactSet_eq j ψ t U hanti f hf, ncard_sdiff_union (X := levelSet j ψ (U f))
    (Y := {χ | 1 ≤ f.1 ∧ χ ∈ levelSet j ψ (U (f.1 - 1, f.2))})
    (Z := {χ | t = .split ∧ 1 ≤ f.2 ∧ χ ∈ levelSet j ψ (U (f.1, f.2 - 1))})
    (fun χ hχ ↦ hsub _ (Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩) hχ.2)
    (fun χ hχ ↦ hsub _ (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩) hχ.2.2)]
  have hY : {χ | 1 ≤ f.1 ∧ χ ∈ levelSet j ψ (U (f.1 - 1, f.2))} =
      if 1 ≤ f.1 then levelSet j ψ (U (f.1 - 1, f.2)) else ∅ := by
    split_ifs with h <;> ext χ <;> simp [h]
  have hZ : {χ | t = .split ∧ 1 ≤ f.2 ∧ χ ∈ levelSet j ψ (U (f.1, f.2 - 1))} =
      if t = .split ∧ 1 ≤ f.2 then levelSet j ψ (U (f.1, f.2 - 1)) else ∅ := by
    split_ifs with h
    · ext χ; simp [h.1, h.2]
    · ext χ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' ↦ h ⟨h'.1, h'.2.1⟩
  have hYZ : {χ | 1 ≤ f.1 ∧ χ ∈ levelSet j ψ (U (f.1 - 1, f.2))} ∩
      {χ | t = .split ∧ 1 ≤ f.2 ∧ χ ∈ levelSet j ψ (U (f.1, f.2 - 1))} =
      if 1 ≤ f.1 ∧ t = .split ∧ 1 ≤ f.2 then levelSet j ψ (U (f.1 - 1, f.2 - 1)) else ∅ := by
    split_ifs with h
    · obtain ⟨h1, ht, h2⟩ := h
      have hs := hsup ht (f.1 - 1) (f.2 - 1)
      rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at hs
      ext χ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, levelSet, h1, ht, h2, true_and]
      rw [← hs, sup_le_iff]
      tauto
    · ext χ
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' ↦ h ⟨h'.1.1, h'.2.1, h'.2.2.1⟩
  rw [hYZ, hY, hZ]
  clear hY hZ hYZ hsub hsup hanti hf
  obtain ⟨x, y⟩ := f
  dsimp only
  rcases t with _ | _ | _ <;>
  · rcases Nat.eq_zero_or_pos x with rfl | h1 <;> rcases Nat.eq_zero_or_pos y with rfl | h2 <;>
      simp [Finset.sum_range_succ, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero.mp, *] <;> ring

end Exact

/-! ## 5. From the abstract count to `r(𝔤)` -/

instance neZero_pow_prime {p K : ℕ} [hp : Fact p.Prime] : NeZero (p ^ K) :=
  ⟨pow_ne_zero _ hp.out.ne_zero⟩

/-- `s_p`: the exponent of `p` in the conductor of `ψ`. -/
def condExpOf (p : ℕ) {K : ℕ} (ψ : DirichletCharacter ℂ (p ^ K)) : ℕ :=
  (DirichletCharacter.conductor ψ).factorization p

theorem factorsThrough_pow_iff {p K v : ℕ} [hp : Fact p.Prime] (ψ : DirichletCharacter ℂ (p ^ K))
    (hv : v ≤ K) : ψ.FactorsThrough (p ^ v) ↔ condExpOf p ψ ≤ v := by
  rw [← DirichletCharacter.mem_conductorSet_iff,
    DirichletCharacter.mem_conductorSet_iff_conductor_dvd _ (pow_dvd_pow p hv)]
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).1 (DirichletCharacter.conductor_dvd_level ψ)
  rw [condExpOf, hi, Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self hp.out,
    smul_eq_mul, mul_one, Nat.pow_dvd_pow_iff_le_right (Nat.Prime.one_lt hp.out)]

theorem rCount_eq_rLocal {p K : ℕ} [hp : Fact p.Prime] (j : (ZMod (p ^ K))ˣ →* G)
    (ψ : DirichletCharacter ℂ (p ^ K)) (U : Subgroup G) (t : LocalSplit) (g : ℕ × ℕ)
    (hv : vExp t g ≤ K) (hcard : Nat.card (G ⧸ U) = unitIndex p t g)
    (hker : ((QuotientGroup.mk' U).comp j).ker = (ZMod.unitsMap (pow_dvd_pow p hv)).ker) :
    rCount j (MulChar.toUnitHom ψ) U = rLocal p t (condExpOf p ψ) g := by
  have hrange : Nat.card ((QuotientGroup.mk' U).comp j).range = Nat.totient (p ^ vExp t g) := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv,
      Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hker).toEquiv,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
        (ZMod.unitsMap_surjective (pow_dvd_pow p hv))).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [rCount, rLocal, hker, hcard, hrange, ← DirichletCharacter.factorsThrough_iff_ker_unitsMap,
    factorsThrough_pow_iff ψ hv]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-! ## 6. Local unit data and the local count `e_p` -/

/-- Local unit data at `p` of type `t`, at an ambient level `p^K`, valid for ideals `𝔤 ∣ 𝔣`:
a finite abelian group `G = O_{F,p}^× / U(ambient)`, the map `j` induced by `ℤ_p^× ⊆ O_{F,p}^×`,
and the images `U(𝔤)` of the principal congruence subgroups, with `#(G/U(𝔤))` and the kernel of
`ℤ_p^× → G/U(𝔤)` as in the manuscript. -/
structure LocalUnitData (p K : ℕ) (t : LocalSplit) (f : ℕ × ℕ) where
  /-- `O_{F,p}^×` modulo the ambient congruence subgroup. -/
  G : Type
  [commGroup : CommGroup G]
  [finite : Finite G]
  /-- The map induced by `ℤ_p^× ⊆ O_{F,p}^×`. -/
  j : (ZMod (p ^ K))ˣ →* G
  /-- The image of `U(𝔤)`. -/
  U : ℕ × ℕ → Subgroup G
  anti : ∀ g g' : ℕ × ℕ, g ≤ g' → U g' ≤ U g
  sup : t = .split → ∀ a b, U (a, b + 1) ⊔ U (a + 1, b) = U (a, b)
  v_le : ∀ g ≤ f, vExp t g ≤ K
  card_quot : ∀ g ≤ f, IsLocalIdeal t g → Nat.card (G ⧸ U g) = unitIndex p t g
  ker_eq : ∀ g (hg : g ≤ f), IsLocalIdeal t g →
    ((QuotientGroup.mk' (U g)).comp j).ker = (ZMod.unitsMap (pow_dvd_pow p (v_le g hg))).ker

attribute [instance] LocalUnitData.commGroup LocalUnitData.finite

/-- **Local count.** For local unit data, the number of characters of `O_{F,p}^×` of conductor
exactly `𝔣_p` restricting to `ψ` on `ℤ_p^×` is `e_p(𝔣_p)` with `s_p` the conductor exponent of
`ψ`. -/
theorem ncard_exactSet_eq_eLocal {p K : ℕ} [Fact p.Prime] {t : LocalSplit} {f : ℕ × ℕ}
    (L : LocalUnitData p K t f) (ψ : DirichletCharacter ℂ (p ^ K)) (hf : IsLocalIdeal t f) :
    ((exactSet L.j (MulChar.toUnitHom ψ) t L.U f).ncard : ℤ) = eLocal p t (condExpOf p ψ) f := by
  rw [ncard_exactSet _ _ t L.U L.anti L.sup f hf, eLocal]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hab
  · have hg : (f.1 - a, f.2 - b) ≤ f := Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩
    have hgi : IsLocalIdeal t (f.1 - a, f.2 - b) := by
      rcases hf with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    rw [ncard_levelSet, rCount_eq_rLocal L.j ψ _ t _ (L.v_le _ hg) (L.card_quot _ hg hgi)
      (L.ker_eq _ hg hgi)]
  · rfl

/-! ## 7. The actual split case: `O_{F,p} = ℤ_p × ℤ_p`

At ambient level `p^K`, `O_{F,p}^× / U(p^K) = (ℤ/p^K)ˣ × (ℤ/p^K)ˣ`, `ℤ_p^×` embeds diagonally,
and `U(𝔭^a 𝔭̄^b)` is the product of the kernels of reduction modulo `p^a` and `p^b`. -/

/-- `ℤ_p^× → O_{F,p}^×/U(p^K)` for split `p`: the diagonal. -/
def diag (p K : ℕ) : (ZMod (p ^ K))ˣ →* (ZMod (p ^ K))ˣ × (ZMod (p ^ K))ˣ :=
  (MonoidHom.id _).prod (MonoidHom.id _)

/-- `U(𝔭^a 𝔭̄^b)` modulo `U(p^K)`. -/
def splitU (p K : ℕ) (g : ℕ × ℕ) : Subgroup ((ZMod (p ^ K))ˣ × (ZMod (p ^ K))ˣ) :=
  (ZMod.unitsMap (pow_dvd_pow p (min_le_right g.1 K))).ker.prod
    (ZMod.unitsMap (pow_dvd_pow p (min_le_right g.2 K))).ker

theorem ker_unitsMap_anti {n m d : ℕ} (hdm : d ∣ m) (hmn : m ∣ n) (hdn : d ∣ n) :
    (ZMod.unitsMap hmn).ker ≤ (ZMod.unitsMap hdn).ker := by
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  rw [← ZMod.unitsMap_comp hdm hmn, MonoidHom.comp_apply, hx, map_one]

theorem mem_ker_unitsMap_congr {p K d e : ℕ} (h₁ : p ^ d ∣ p ^ K) (h₂ : p ^ e ∣ p ^ K)
    (hde : d = e) (x : (ZMod (p ^ K))ˣ) :
    x ∈ (ZMod.unitsMap h₁).ker ↔ x ∈ (ZMod.unitsMap h₂).ker := by
  subst hde; rfl

theorem splitU_anti (p K : ℕ) (g g' : ℕ × ℕ) (h : g ≤ g') : splitU p K g' ≤ splitU p K g :=
  Subgroup.prod_mono
    (ker_unitsMap_anti (pow_dvd_pow p (min_le_min_right K (Prod.mk_le_mk.mp h).1)) _ _)
    (ker_unitsMap_anti (pow_dvd_pow p (min_le_min_right K (Prod.mk_le_mk.mp h).2)) _ _)

theorem prod_sup_prod {A B : Type*} [Group A] [Group B] {S S' : Subgroup A} {T T' : Subgroup B}
    (hS : S' ≤ S) (hT : T' ≤ T) : S.prod T' ⊔ S'.prod T = S.prod T := by
  refine le_antisymm (sup_le (Subgroup.prod_mono le_rfl hT) (Subgroup.prod_mono hS le_rfl)) ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have : ((x, y) : A × B) = (x, 1) * (1, y) := by simp
  rw [this]
  exact Subgroup.mul_mem_sup ⟨hx, T'.one_mem⟩ ⟨S'.one_mem, hy⟩

theorem splitU_sup (p K a b : ℕ) :
    splitU p K (a, b + 1) ⊔ splitU p K (a + 1, b) = splitU p K (a, b) :=
  prod_sup_prod
    (ker_unitsMap_anti (pow_dvd_pow p (min_le_min_right K (Nat.le_succ a))) _ _)
    (ker_unitsMap_anti (pow_dvd_pow p (min_le_min_right K (Nat.le_succ b))) _ _)

theorem card_quot_splitU {p K : ℕ} [Fact p.Prime] (g : ℕ × ℕ) (h1 : g.1 ≤ K) (h2 : g.2 ≤ K) :
    Nat.card (((ZMod (p ^ K))ˣ × (ZMod (p ^ K))ˣ) ⧸ splitU p K g) = unitIndex p .split g := by
  let φ := (ZMod.unitsMap (pow_dvd_pow p (min_le_right g.1 K))).prodMap
    (ZMod.unitsMap (pow_dvd_pow p (min_le_right g.2 K)))
  have hφ : Function.Surjective φ :=
    Prod.map_surjective.mpr ⟨ZMod.unitsMap_surjective _, ZMod.unitsMap_surjective _⟩
  have hker : φ.ker = splitU p K g := MonoidHom.ker_prodMap _ _
  rw [← Nat.card_congr (QuotientGroup.quotientMulEquivOfEq hker).toEquiv,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, unitIndex, min_eq_left h1, min_eq_left h2]

theorem ker_splitU {p K : ℕ} (g : ℕ × ℕ) (hv : vExp .split g ≤ K) :
    ((QuotientGroup.mk' (splitU p K g)).comp (diag p K)).ker =
      (ZMod.unitsMap (pow_dvd_pow p hv)).ker := by
  have h1 : g.1 ≤ K := le_trans (le_max_left _ _) hv
  have h2 : g.2 ≤ K := le_trans (le_max_right _ _) hv
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  simp only [splitU, diag, Subgroup.mem_prod, MonoidHom.prod_apply, MonoidHom.id_apply]
  rw [mem_ker_unitsMap_congr _ (pow_dvd_pow p h1) (min_eq_left h1),
    mem_ker_unitsMap_congr _ (pow_dvd_pow p h2) (min_eq_left h2)]
  constructor
  · rintro ⟨ha, hb⟩
    rcases max_choice g.1 g.2 with h | h
    · exact (mem_ker_unitsMap_congr _ _ (by simp [vExp, h]) x).mp ha
    · exact (mem_ker_unitsMap_congr _ _ (by simp [vExp, h]) x).mp hb
  · intro hx
    exact ⟨ker_unitsMap_anti (pow_dvd_pow p (le_max_left g.1 g.2)) _ _ hx,
      ker_unitsMap_anti (pow_dvd_pow p (le_max_right g.1 g.2)) _ _ hx⟩

/-- The actual split local unit data, valid for `𝔣 = 𝔭^x 𝔭̄^y` with `max x y ≤ K`. -/
def splitData (p K : ℕ) [Fact p.Prime] (f : ℕ × ℕ) (hf : vExp .split f ≤ K) :
    LocalUnitData p K .split f where
  G := (ZMod (p ^ K))ˣ × (ZMod (p ^ K))ˣ
  j := diag p K
  U := splitU p K
  anti := splitU_anti p K
  sup := fun _ ↦ splitU_sup p K
  v_le := fun g hg ↦ le_trans (max_le_max (Prod.mk_le_mk.mp hg).1 (Prod.mk_le_mk.mp hg).2) hf
  card_quot := fun g hg _ ↦ by
    have hv := le_trans (max_le_max (Prod.mk_le_mk.mp hg).1 (Prod.mk_le_mk.mp hg).2) hf
    exact card_quot_splitU g (le_trans (le_max_left _ _) hv) (le_trans (le_max_right _ _) hv)
  ker_eq := fun g hg _ ↦
    ker_splitU g (le_trans (max_le_max (Prod.mk_le_mk.mp hg).1 (Prod.mk_le_mk.mp hg).2) hf)

/-- **Split local count, unconditional.** -/
theorem split_local_count (p K : ℕ) [Fact p.Prime] (ψ : DirichletCharacter ℂ (p ^ K))
    (f : ℕ × ℕ) (hf : vExp .split f ≤ K) :
    ((exactSet (diag p K) (MulChar.toUnitHom ψ) .split (splitU p K) f).ncard : ℤ) =
      eLocal p .split (condExpOf p ψ) f := by
  have h := ncard_exactSet_eq_eLocal (splitData p K f hf) ψ (Or.inl rfl)
  exact h

/-! ## 8. Local-to-global: the count of Lemma 6.2

The finite part of a Hecke character `ξ` of conductor `𝔣` is a character of
`Ô_F^× / U(𝔣) = ∏_p O_{F,p}^× / U(𝔣_p)`. We index the primes `p ∣ N(𝔣)` (or any finite set of
primes containing them) by a finite type `ι`, and the global group is `∀ i, G_i`.
The condition `∏_𝔭 ξ_𝔭(u) = u` for `u ∈ O_F^×` is the unit condition `ξ (w u) = η u` for the
diagonal embedding `w : O_F^× → ∏_p G_p` and the infinity type `η : O_F^× → ℂˣ`. -/

section Global

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Gl : ι → Type} [∀ i, CommGroup (Gl i)]
  [∀ i, Finite (Gl i)]

/-- The local component `ξ_p = ξ|_{G_p}` of a character of `∏_p G_p`. -/
def localComp (ξ : (∀ i, Gl i) →* ℂˣ) (i : ι) : Gl i →* ℂˣ :=
  ξ.comp (MonoidHom.mulSingle Gl i)

/-- Characters of `∏_p G_p` with local components in prescribed sets `S_p`, satisfying the unit
condition. -/
def globalSet (S : ∀ i, Set (Gl i →* ℂˣ)) {W : Type} [Group W] (w : W →* ∀ i, Gl i)
    (η : W →* ℂˣ) : Set ((∀ i, Gl i) →* ℂˣ) :=
  {ξ | (∀ i, localComp ξ i ∈ S i) ∧ ∀ u, ξ (w u) = η u}

theorem localComp_injective {ξ ξ' : (∀ i, Gl i) →* ℂˣ} (h : ∀ i, localComp ξ i = localComp ξ' i) :
    ξ = ξ' :=
  MonoidHom.functions_ext _ _ _ fun i x ↦ congrArg (fun φ : Gl i →* ℂˣ ↦ φ x) (h i)

theorem exists_of_localComp (χ : ∀ i, Gl i →* ℂˣ) :
    ∃ ξ : (∀ i, Gl i) →* ℂˣ, ∀ i, localComp ξ i = χ i :=
  ⟨(Pi.monoidHomMulEquiv Gl ℂˣ).symm χ, fun i ↦
    congrFun ((Pi.monoidHomMulEquiv Gl ℂˣ).apply_symm_apply χ) i⟩

/-- The local components of an admissible global character. -/
def toLocal (S : ∀ i, Set (Gl i →* ℂˣ)) {W : Type} [Group W] (w : W →* ∀ i, Gl i) (η : W →* ℂˣ)
    (ξ : globalSet S w η) : ∀ i, S i :=
  fun i ↦ ⟨localComp ξ.1 i, ξ.2.1 i⟩

theorem toLocal_injective (S : ∀ i, Set (Gl i →* ℂˣ)) {W : Type} [Group W]
    (w : W →* ∀ i, Gl i) (η : W →* ℂˣ) : Function.Injective (toLocal S w η) := fun _ _ h ↦
  Subtype.ext (localComp_injective fun i ↦ congrArg Subtype.val (congrFun h i))

/-- **Local-to-global bound.** The admissible global characters number at most
`∏_p #S_p`. -/
theorem ncard_globalSet_le (S : ∀ i, Set (Gl i →* ℂˣ)) {W : Type} [Group W]
    (w : W →* ∀ i, Gl i) (η : W →* ℂˣ) :
    (globalSet S w η).ncard ≤ ∏ i, (S i).ncard := by
  rw [← Nat.card_coe_set_eq]
  calc Nat.card (globalSet S w η) ≤ Nat.card (∀ i, S i) :=
        Nat.card_le_card_of_injective _ (toLocal_injective S w η)
    _ = ∏ i, (S i).ncard := by rw [Nat.card_pi]; simp only [Nat.card_coe_set_eq]

/-- **Local-to-global equality.** If the unit condition follows from the local conditions, the
admissible global characters number exactly `∏_p #S_p`. -/
theorem ncard_globalSet_eq (S : ∀ i, Set (Gl i →* ℂˣ)) {W : Type} [Group W]
    (w : W →* ∀ i, Gl i) (η : W →* ℂˣ)
    (hauto : ∀ ξ : (∀ i, Gl i) →* ℂˣ, (∀ i, localComp ξ i ∈ S i) → ∀ u, ξ (w u) = η u) :
    (globalSet S w η).ncard = ∏ i, (S i).ncard := by
  rw [← Nat.card_coe_set_eq]
  calc Nat.card (globalSet S w η) = Nat.card (∀ i, S i) := by
        refine Nat.card_eq_of_bijective _ ⟨toLocal_injective S w η, fun χ ↦ ?_⟩
        obtain ⟨ξ, hξ⟩ := exists_of_localComp fun i ↦ (χ i).1
        have hloc : ∀ i, localComp ξ i ∈ S i := fun i ↦ (hξ i).symm ▸ (χ i).2
        exact ⟨⟨ξ, hloc, hauto ξ hloc⟩, funext fun i ↦ Subtype.ext (hξ i)⟩
    _ = ∏ i, (S i).ncard := by rw [Nat.card_pi]; simp only [Nat.card_coe_set_eq]

/-- **The unit condition is automatic when `O_F^× = {±1}` (`D > 4`).** If every global unit is
`1` or `u₀ = -1`, `u₀` maps to `(j_p(-1))_p`, the infinity type sends it to `-1`, each local
component restricts to `ψ_p = ω_p^{-1}` on `ℤ_p^×`, and `∏_p ψ_p(-1) = -1` (i.e. `ω` is odd), then
every character with these local components satisfies the unit condition. -/
theorem unitCond_of_pm_one {Kl : ι → Type} [∀ i, Group (Kl i)] (j : ∀ i, Kl i →* Gl i)
    (ψ : ∀ i, Kl i →* ℂˣ) (m : ∀ i, Kl i) (S : ∀ i, Set (Gl i →* ℂˣ))
    (hS : ∀ i, S i ⊆ {χ | χ.comp (j i) = ψ i}) {W : Type} [Group W] (w : W →* ∀ i, Gl i)
    (η : W →* ℂˣ) (u₀ : W) (hW : ∀ u : W, u = 1 ∨ u = u₀) (hw : w u₀ = fun i ↦ j i (m i))
    (hη : η u₀ = -1) (hodd : ∏ i, ψ i (m i) = -1) :
    ∀ ξ : (∀ i, Gl i) →* ℂˣ, (∀ i, localComp ξ i ∈ S i) → ∀ u, ξ (w u) = η u := by
  intro ξ hξ u
  rcases hW u with rfl | rfl
  · simp
  · rw [hw, hη, ← hodd, ← Finset.univ_prod_mulSingle (fun i ↦ j i (m i)), map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h := hS i (hξ i)
    simp only [Set.mem_ofPred_eq] at h
    rw [← h]
    rfl

end Global

/-! ## 9. Lemma 6.2 for a family of local data -/

/-- Local data at each prime `p ∣ N(𝔣)`: the prime, its splitting type, the local conductor
`𝔣_p`, the local unit data and `ψ_p = ω_p^{-1}` on `(ℤ/p^K)ˣ`. -/
structure LocalFamily (ι : Type) where
  p : ι → ℕ
  K : ι → ℕ
  t : ι → LocalSplit
  f : ι → ℕ × ℕ
  prime : ∀ i, (p i).Prime
  data : ∀ i, LocalUnitData (p i) (K i) (t i) (f i)
  ψ : ∀ i, DirichletCharacter ℂ (p i ^ K i)
  isIdeal : ∀ i, IsLocalIdeal (t i) (f i)

/-- The local characters of `O_{F,p}^×` of conductor exactly `𝔣_p` restricting to `ψ_p`. -/
def LocalFamily.S {ι : Type} (F : LocalFamily ι) (i : ι) : Set ((F.data i).G →* ℂˣ) :=
  exactSet (F.data i).j (MulChar.toUnitHom (F.ψ i)) (F.t i) (F.data i).U (F.f i)

/-- `∏_p e_p(𝔣_p, ω_p)`. -/
def LocalFamily.eProd {ι : Type} [Fintype ι] (F : LocalFamily ι) : ℤ :=
  ∏ i, eLocal (F.p i) (F.t i) (condExpOf (F.p i) (F.ψ i)) (F.f i)

theorem LocalFamily.ncard_S {ι : Type} (F : LocalFamily ι) (i : ι) :
    ((F.S i).ncard : ℤ) = eLocal (F.p i) (F.t i) (condExpOf (F.p i) (F.ψ i)) (F.f i) :=
  haveI : Fact (F.p i).Prime := ⟨F.prime i⟩
  ncard_exactSet_eq_eLocal (F.data i) (F.ψ i) (F.isIdeal i)

/-- **Lemma 6.2, finite part.** The characters of `∏_p O_{F,p}^×/U(𝔣_p)` with local conductors
`𝔣_p`, restrictions `ω_p^{-1}` and the unit condition number at most `∏_p e_p(𝔣_p, ω_p)`, with
equality when `O_F^× = {±1}` and `ω` is odd. -/
theorem lemma62_finite {ι : Type} [Fintype ι] [DecidableEq ι] (F : LocalFamily ι) {W : Type}
    [Group W] (w : W →* ∀ i, (F.data i).G) (η : W →* ℂˣ) :
    ((globalSet F.S w η).ncard : ℤ) ≤ F.eProd ∧
    (∀ u₀ : W, (∀ u, u = 1 ∨ u = u₀) → w u₀ = (fun i ↦ (F.data i).j (-1)) → η u₀ = -1 →
      ∏ i, MulChar.toUnitHom (F.ψ i) (-1) = -1 → ((globalSet F.S w η).ncard : ℤ) = F.eProd) := by
  have hprod : ((∏ i, (F.S i).ncard : ℕ) : ℤ) = F.eProd := by
    rw [Nat.cast_prod, LocalFamily.eProd]
    exact Finset.prod_congr rfl fun i _ ↦ F.ncard_S i
  refine ⟨?_, fun u₀ hW hw hη hodd ↦ ?_⟩
  · rw [← hprod]; exact_mod_cast ncard_globalSet_le F.S w η
  · rw [← hprod, ncard_globalSet_eq F.S w η (unitCond_of_pm_one (fun i ↦ (F.data i).j)
      (fun i ↦ MulChar.toUnitHom (F.ψ i)) (fun _ ↦ -1) F.S (fun i _ h ↦ h.1) w η u₀ hW hw hη hodd)]

/-- **Named input (not proved here): the idele class group sequence.** Restricting a Hecke
character `ξ` as in Proposition 6.1 with conductor `𝔣` and `ξ((n)) = n ω(n)` to `Ô_F^×` lands in
the admissible finite parts, and each admissible finite part extends to exactly `h(-D)` such
`ξ`, because `𝔸_F^× / (F^× ℂ^× Ô_F^×)` is the class group. Tau Ceti and Mathlib have no Hecke
characters of imaginary quadratic fields, so this is an explicit hypothesis. -/
structure HeckeRestriction {ι : Type} {Gl : ι → Type} [∀ i, CommGroup (Gl i)] (X : Type)
    (Ξ : Set ((∀ i, Gl i) →* ℂˣ)) (h : ℕ) where
  res : X → ((∀ i, Gl i) →* ℂˣ)
  mapsTo : ∀ x, res x ∈ Ξ
  fiber : ∀ ξ ∈ Ξ, Nat.card {x // res x = ξ} = h

theorem HeckeRestriction.card_eq {ι : Type} [Fintype ι] {Gl : ι → Type} [∀ i, CommGroup (Gl i)]
    [∀ i, Finite (Gl i)] {X : Type} [Finite X] {Ξ : Set ((∀ i, Gl i) →* ℂˣ)} {h : ℕ}
    (R : HeckeRestriction X Ξ h) : Nat.card X = h * Ξ.ncard := by
  classical
  let r : X → Ξ := fun x ↦ ⟨R.res x, R.mapsTo x⟩
  have hfib : ∀ ξ : Ξ, Nat.card {x // r x = ξ} = h := fun ξ ↦ by
    rw [← R.fiber ξ.1 ξ.2]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ Subtype.ext_iff)
  have : Fintype Ξ := Fintype.ofFinite Ξ
  have : ∀ ξ : Ξ, Finite {x // r x = ξ} := fun _ ↦ inferInstance
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv r), Nat.card_sigma,
    Finset.sum_congr rfl (fun ξ _ ↦ hfib ξ), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- **Lemma 6.2** (conditional on the named class-group input `HeckeRestriction`). The number of
Hecke characters as in Proposition 6.1 with conductor `𝔣` and `ξ((n)) = n ω(n)` is at most
`h(-D) ∏_p e_p(𝔣_p, ω_p)`, with equality when `O_F^× = {±1}` (`D > 4`). -/
theorem lemma62 {ι : Type} [Fintype ι] [DecidableEq ι] (F : LocalFamily ι) {W : Type} [Group W]
    (w : W →* ∀ i, (F.data i).G) (η : W →* ℂˣ) (X : Type) [Finite X] (h : ℕ)
    (R : HeckeRestriction X (globalSet F.S w η) h) :
    (Nat.card X : ℤ) ≤ h * F.eProd ∧
    (∀ u₀ : W, (∀ u, u = 1 ∨ u = u₀) → w u₀ = (fun i ↦ (F.data i).j (-1)) → η u₀ = -1 →
      ∏ i, MulChar.toUnitHom (F.ψ i) (-1) = -1 → (Nat.card X : ℤ) = h * F.eProd) := by
  obtain ⟨hle, heq⟩ := lemma62_finite F w η
  rw [R.card_eq, Nat.cast_mul]
  exact ⟨mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _),
    fun u₀ hW hw hη hodd ↦ by rw [heq u₀ hW hw hη hodd]⟩

/-! ## 10. Endpoint -/

/-- **Stage endpoint.** (1) The actual split local count equals `e_p`. (2) For any local unit
data (in particular the inert and ramified quotients, once their two arithmetic fields are
supplied) the conductor-graded count equals `e_p`. (3) The local-to-global bound of Lemma 6.2
for the finite parts, with equality when `O_F^× = {±1}` and `ω` is odd. (4) Lemma 6.2 itself,
given the class-group restriction data. -/
theorem result :
    (∀ (p K : ℕ) [Fact p.Prime] (ψ : DirichletCharacter ℂ (p ^ K)) (f : ℕ × ℕ),
      vExp .split f ≤ K →
      ((exactSet (diag p K) (MulChar.toUnitHom ψ) .split (splitU p K) f).ncard : ℤ) =
        eLocal p .split (condExpOf p ψ) f) ∧
    (∀ (p K : ℕ) [Fact p.Prime] (t : LocalSplit) (f : ℕ × ℕ) (L : LocalUnitData p K t f)
        (ψ : DirichletCharacter ℂ (p ^ K)), IsLocalIdeal t f →
      ((exactSet L.j (MulChar.toUnitHom ψ) t L.U f).ncard : ℤ) = eLocal p t (condExpOf p ψ) f) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F : LocalFamily ι) (W : Type) [Group W]
        (w : W →* ∀ i, (F.data i).G) (η : W →* ℂˣ),
      ((globalSet F.S w η).ncard : ℤ) ≤ F.eProd ∧
      (∀ u₀ : W, (∀ u, u = 1 ∨ u = u₀) → w u₀ = (fun i ↦ (F.data i).j (-1)) → η u₀ = -1 →
        ∏ i, MulChar.toUnitHom (F.ψ i) (-1) = -1 → ((globalSet F.S w η).ncard : ℤ) = F.eProd)) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F : LocalFamily ι) (W : Type) [Group W]
        (w : W →* ∀ i, (F.data i).G) (η : W →* ℂˣ) (X : Type) [Finite X] (h : ℕ),
      HeckeRestriction X (globalSet F.S w η) h →
      (Nat.card X : ℤ) ≤ h * F.eProd ∧
      (∀ u₀ : W, (∀ u, u = 1 ∨ u = u₀) → w u₀ = (fun i ↦ (F.data i).j (-1)) → η u₀ = -1 →
        ∏ i, MulChar.toUnitHom (F.ψ i) (-1) = -1 → (Nat.card X : ℤ) = h * F.eProd)) :=
  ⟨fun p K _ ψ f hf ↦ split_local_count p K ψ f hf,
    fun _ _ _ _ _ L ψ hf ↦ ncard_exactSet_eq_eLocal L ψ hf,
    fun _ _ _ F _ _ w η ↦ lemma62_finite F w η,
    fun _ _ _ F _ _ w η X _ h R ↦ lemma62 F w η X h R⟩

end

end Paper60.CMBridgeWork.LocalCharacterCount
