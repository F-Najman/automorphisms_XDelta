import Paper60.IndependentWork.HeckeChainDecomposition.Result

/-! # Hecke chains: the first step of `T_ℓ` as the `ℓ+1` Hecke coset matrices

See `HANDOFF.md` in this directory for the precise scope. -/

namespace Paper60.IndependentWork.HeckeChainsArithmetic

open Paper60.IndependentWork.HeckeChainDecomposition

section Plane

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

/-- Generators of the `ℓ+1` lines of `(ℤ/ℓ)²`: `none ↦ (0,1)`, `some b ↦ (1,b)`. -/
def lineVec : Option (ZMod ℓ) → ZMod ℓ × ZMod ℓ
  | none => (0, 1)
  | some b => (1, b)

lemma smul_mem_zmultiples (r : ZMod ℓ) (g : ZMod ℓ × ZMod ℓ) :
    r • g ∈ AddSubgroup.zmultiples g := by
  have : r • g = r.val • g := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_zmod_val]
  rw [this]
  exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples g) _

lemma zmultiples_smul {r : ZMod ℓ} (hr : r ≠ 0) (g : ZMod ℓ × ZMod ℓ) :
    AddSubgroup.zmultiples (r • g) = AddSubgroup.zmultiples g := by
  apply le_antisymm
  · rw [AddSubgroup.zmultiples_le]; exact smul_mem_zmultiples ℓ r g
  · rw [AddSubgroup.zmultiples_le]
    have h := smul_mem_zmultiples ℓ r⁻¹ (r • g)
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at h

lemma card_zmultiples_of_ne_zero {g : ZMod ℓ × ZMod ℓ} (hg : g ≠ 0) :
    Nat.card (AddSubgroup.zmultiples g) = ℓ := by
  rw [Nat.card_zmultiples]
  apply addOrderOf_eq_prime
  · ext <;> simp
  · exact hg

lemma lineVec_ne_zero (i : Option (ZMod ℓ)) : lineVec ℓ i ≠ 0 := by
  cases i <;> simp [lineVec, Prod.ext_iff]

/-- Every subgroup of order `ℓ` of `(ℤ/ℓ)²` is one of the `ℓ+1` lines. -/
lemma exists_line {K : AddSubgroup (ZMod ℓ × ZMod ℓ)} (hK : Nat.card K = ℓ) :
    ∃ i, K = AddSubgroup.zmultiples (lineVec ℓ i) := by
  have h1 : 1 < Nat.card K := by rw [hK]; exact hℓ.out.one_lt
  have := Finite.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨⟨g, hgK⟩, hg⟩ := exists_ne (0 : K)
  have hg0 : g ≠ 0 := fun h => hg (Subtype.ext h)
  have hKg : K = AddSubgroup.zmultiples g := by
    symm
    apply AddSubgroup.eq_of_le_of_card_ge
    · rw [AddSubgroup.zmultiples_le]; exact hgK
    · rw [hK, card_zmultiples_of_ne_zero ℓ hg0]
  obtain ⟨a, c⟩ := g
  by_cases ha : a = 0
  · subst ha
    have hc : c ≠ 0 := by rintro rfl; exact hg0 rfl
    refine ⟨none, ?_⟩
    rw [hKg, ← zmultiples_smul ℓ hc (lineVec ℓ none)]
    simp [lineVec]
  · refine ⟨some (c * a⁻¹), ?_⟩
    rw [hKg, ← zmultiples_smul ℓ ha (lineVec ℓ (some (c * a⁻¹)))]
    simp [lineVec, mul_assoc, inv_mul_cancel₀ ha, mul_comm a]

lemma lineVec_injective :
    Function.Injective (fun i => AddSubgroup.zmultiples (lineVec ℓ i)) := by
  intro i j hij
  have hmem : lineVec ℓ i ∈ AddSubgroup.zmultiples (lineVec ℓ j) := by
    simp only at hij; rw [← hij]; exact AddSubgroup.mem_zmultiples _
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  cases i <;> cases j <;> simp [lineVec, Prod.ext_iff, zsmul_eq_mul] at hk ⊢
  · rename_i b
    rw [hk.1] at hk; simp at hk
  · rename_i b
    rw [hk.1] at hk; simp at hk; exact hk.symm

end Plane

section Torsion

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (m : ℕ)

/-- `x ↦ ℓ^m x : ℤ/ℓ → ℤ/ℓ^(m+1)`. -/
noncomputable def emb1 : ZMod ℓ →+ ZMod (ℓ ^ (m + 1)) :=
  ZMod.lift ℓ ⟨zmultiplesHom _ ((ℓ ^ m : ℕ) : ZMod (ℓ ^ (m + 1))), by
    simp only [zmultiplesHom_apply, zsmul_eq_mul, Int.cast_natCast]
    rw [← Nat.cast_mul, ← pow_succ']
    exact ZMod.natCast_self _⟩

lemma emb1_apply (x : ZMod ℓ) : emb1 ℓ m x = ((x.val * ℓ ^ m : ℕ) : ZMod (ℓ ^ (m + 1))) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Int.cast_natCast]
  rw [emb1, ZMod.lift_coe]
  simp [zmultiplesHom_apply, zsmul_eq_mul]

lemma emb1_injective : Function.Injective (emb1 ℓ m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [emb1_apply, ZMod.natCast_eq_zero_iff, pow_succ'] at hx
  have hd : ℓ ∣ x.val := Nat.dvd_of_mul_dvd_mul_right (pow_pos hℓ.out.pos m) hx
  have hlt := ZMod.val_lt x
  have h0 : x.val = 0 := by
    rcases hd with ⟨c, hc⟩
    rcases c with _ | c
    · simpa using hc
    · rw [hc] at hlt; nlinarith
  exact (ZMod.val_eq_zero x).mp h0

/-- The embedding `(ℤ/ℓ)² ≅ E[ℓ] ↪ E[ℓ^(m+1)] = G ℓ (m+1)`, `v ↦ ℓ^m v`. -/
noncomputable def emb : ZMod ℓ × ZMod ℓ →+ G ℓ (m + 1) :=
  AddMonoidHom.prodMap (emb1 ℓ m) (emb1 ℓ m)

lemma emb_injective : Function.Injective (emb ℓ m) := by
  intro x y h
  simp only [emb, AddMonoidHom.prodMap, Prod.ext_iff] at h
  exact Prod.ext (emb1_injective ℓ m h.1) (emb1_injective ℓ m h.2)

lemma range_emb : (emb ℓ m).range = tor ℓ (m + 1) 1 := by
  have hle : (emb ℓ m).range ≤ tor ℓ (m + 1) 1 := by
    rintro _ ⟨v, rfl⟩
    rw [mem_tor, pow_one, ← map_nsmul]
    have : ℓ • v = 0 := by ext <;> simp
    rw [this, map_zero]
  apply AddSubgroup.eq_of_le_of_card_ge hle
  rw [card_tor ℓ (m + 1) (by omega), pow_one]
  have : Nat.card (emb ℓ m).range = Nat.card (ZMod ℓ × ZMod ℓ) :=
    Nat.card_congr (AddMonoidHom.ofInjective (emb_injective ℓ m)).toEquiv.symm
  rw [this]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- The `ℓ+1` subgroups of order `ℓ` of `G ℓ (m+1)`. -/
noncomputable def lineG (i : Option (ZMod ℓ)) : AddSubgroup (G ℓ (m + 1)) :=
  AddSubgroup.zmultiples (emb ℓ m (lineVec ℓ i))

lemma lineG_eq_map (i : Option (ZMod ℓ)) :
    lineG ℓ m i = (AddSubgroup.zmultiples (lineVec ℓ i)).map (emb ℓ m) := by
  rw [lineG, AddMonoidHom.map_zmultiples]

lemma card_lineG (i : Option (ZMod ℓ)) : Nat.card (lineG ℓ m i) = ℓ := by
  rw [lineG_eq_map, ← Nat.card_congr
    (AddSubgroup.equivMapOfInjective _ _ (emb_injective ℓ m)).toEquiv]
  exact card_zmultiples_of_ne_zero ℓ (lineVec_ne_zero ℓ i)

lemma lineG_injective : Function.Injective (lineG ℓ m) := by
  intro i j h
  rw [lineG_eq_map, lineG_eq_map] at h
  exact lineVec_injective ℓ (AddSubgroup.map_injective (emb_injective ℓ m) h)

/-- **Classification.** A subgroup of `E[ℓ^(m+1)]` has order `ℓ` iff it is one of the `lineG i`. -/
lemma card_eq_prime_iff (K : AddSubgroup (G ℓ (m + 1))) :
    Nat.card K = ℓ ↔ ∃ i, K = lineG ℓ m i := by
  constructor
  · intro hK
    have hle : K ≤ (emb ℓ m).range := by
      rw [range_emb]
      intro x hx
      rw [mem_tor, pow_one]
      have := card_nsmul_eq_zero' (G := K) (x := ⟨x, hx⟩)
      rw [hK] at this
      exact congrArg Subtype.val this
    have hmap : (K.comap (emb ℓ m)).map (emb ℓ m) = K := AddSubgroup.map_comap_eq_self hle
    have hcard : Nat.card (K.comap (emb ℓ m)) = ℓ := by
      rw [Nat.card_congr (AddSubgroup.equivMapOfInjective _ _ (emb_injective ℓ m)).toEquiv,
        hmap, hK]
    obtain ⟨i, hi⟩ := exists_line ℓ hcard
    exact ⟨i, by rw [lineG_eq_map, ← hi, hmap]⟩
  · rintro ⟨i, rfl⟩
    exact card_lineG ℓ m i

/-- Reduction `ℤ² → (ℤ/ℓ^(m+1))² = ℓ^{-(m+1)}Λ/Λ` in lattice coordinates `(a,c) ↔ aτ+c`. -/
noncomputable def cast2 : ℤ × ℤ →+ G ℓ (m + 1) :=
  AddMonoidHom.prodMap (Int.castAddHom _) (Int.castAddHom _)

lemma cast2_apply (v : ℤ × ℤ) : cast2 ℓ m v = ((v.1 : ZMod (ℓ ^ (m + 1))), (v.2 : ZMod _)) := rfl

/-- The `ℓ+1` Hecke coset matrices of `Γ \ Γ diag(1,ℓ) Γ` (acting on rows `(τ,1)`):
`none ↦ [[ℓ,0],[0,1]]` (τ ↦ ℓτ) and `some b ↦ [[1,b],[0,ℓ]]` (τ ↦ (τ+b)/ℓ). -/
def cosetMat : Option (ZMod ℓ) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(ℓ : ℤ), 0; 0, 1]
  | some b => !![1, (b.val : ℤ); 0, (ℓ : ℤ)]

/-- Exponent of the diamond shift: `ℓ^e · (0,1)` is the level vector in the new basis. -/
def diamondExp : Option (ZMod ℓ) → ℕ
  | none => 1
  | some _ => 0

lemma det_cosetMat (i : Option (ZMod ℓ)) : (cosetMat ℓ i).det = ℓ := by
  cases i <;> simp [cosetMat, Matrix.det_fin_two]

/-- The level vector `(0,1)` (the point `1/N`) satisfies `ℓ·(0,1) = (0,ℓ^e) α_i`, i.e. in
the basis `ℓ⁻¹ α_i` of the superlattice it has coordinates `(0, ℓ^e)`: the new level
structure is `⟨ℓ⟩^e` of the old one. -/
lemma vecMul_cosetMat_diamond (i : Option (ZMod ℓ)) :
    Matrix.vecMul ![0, (ℓ : ℤ) ^ diamondExp ℓ i] (cosetMat ℓ i) = ![0, (ℓ : ℤ)] := by
  cases i <;> ext j <;> fin_cases j <;>
    simp [cosetMat, diamondExp, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

lemma mem_zmultiples_cast2_iff (r v : ℤ × ℤ) :
    cast2 ℓ m v ∈ AddSubgroup.zmultiples (cast2 ℓ m r) ↔
      ∃ k : ℤ, ((ℓ ^ (m + 1) : ℕ) : ℤ) ∣ v.1 - k * r.1 ∧ ((ℓ ^ (m + 1) : ℕ) : ℤ) ∣ v.2 - k * r.2 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  rw [← map_zsmul, cast2_apply, cast2_apply, Prod.ext_iff]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]

lemma emb_lineVec (i : Option (ZMod ℓ)) :
    emb ℓ m (lineVec ℓ i) =
      cast2 ℓ m ((ℓ : ℤ) ^ m * cosetMat ℓ i (if i = none then 1 else 0) 0,
        (ℓ : ℤ) ^ m * cosetMat ℓ i (if i = none then 1 else 0) 1) := by
  have he : ∀ v, emb ℓ m v = (emb1 ℓ m v.1, emb1 ℓ m v.2) := fun _ => rfl
  rw [he, cast2_apply]
  cases i with
  | none =>
    simp only [lineVec, emb1_apply, ZMod.val_zero, ZMod.val_one, if_pos rfl]
    simp [cosetMat]
  | some b =>
    simp only [lineVec, emb1_apply, ZMod.val_one, if_neg (Option.some_ne_none b)]
    simp [cosetMat, mul_comm]

/-- **Lattice computation.** The preimage in `ℤ²` of the order-`ℓ` subgroup `lineG i` is the
row lattice of `ℓ^m α_i`. Dividing by `ℓ^(m+1)`, the superlattice of `Λ = ℤτ+ℤ` cut out by
`lineG i` is `ℓ⁻¹` times the row span of `α_i` applied to `(τ,1)`. -/
lemma mem_comap_lineG_iff (i : Option (ZMod ℓ)) (v : ℤ × ℤ) :
    v ∈ (lineG ℓ m i).comap (cast2 ℓ m) ↔
      ∃ x y : ℤ, v.1 = (ℓ : ℤ) ^ m * (x * cosetMat ℓ i 0 0 + y * cosetMat ℓ i 1 0) ∧
        v.2 = (ℓ : ℤ) ^ m * (x * cosetMat ℓ i 0 1 + y * cosetMat ℓ i 1 1) := by
  rw [AddSubgroup.mem_comap, lineG, emb_lineVec, mem_zmultiples_cast2_iff]
  push_cast
  cases i with
  | none =>
    have h00 : cosetMat ℓ none 0 0 = ℓ := by simp [cosetMat]
    have h01 : cosetMat ℓ none 0 1 = 0 := by simp [cosetMat]
    have h10 : cosetMat ℓ none 1 0 = 0 := by simp [cosetMat]
    have h11 : cosetMat ℓ none 1 1 = 1 := by simp [cosetMat]
    rw [if_pos rfl, h00, h01, h10, h11]
    constructor
    · rintro ⟨k, ⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨x, k + ℓ * y, by linear_combination hx, by linear_combination hy⟩
    · rintro ⟨x, y, hx, hy⟩
      exact ⟨y, ⟨x, by linear_combination hx⟩, ⟨0, by linear_combination hy⟩⟩
  | some b =>
    have h00 : cosetMat ℓ (some b) 0 0 = 1 := by simp [cosetMat]
    have h01 : cosetMat ℓ (some b) 0 1 = b.val := by simp [cosetMat]
    have h10 : cosetMat ℓ (some b) 1 0 = 0 := by simp [cosetMat]
    have h11 : cosetMat ℓ (some b) 1 1 = ℓ := by simp [cosetMat]
    rw [if_neg (Option.some_ne_none b), h00, h01, h10, h11]
    constructor
    · rintro ⟨k, ⟨x, hx⟩, ⟨y, hy⟩⟩
      exact ⟨k + ℓ * x, y - x * b.val, by linear_combination hx,
        by linear_combination hy⟩
    · rintro ⟨x, y, hx, hy⟩
      exact ⟨x, ⟨0, by linear_combination hx⟩, ⟨y, by linear_combination hy⟩⟩

open Classical in
/-- **First Hecke step.** Under the moduli description `hT` of `T_ℓ` used in
`HeckeChainDecomposition.result`, `T_ℓ (E, s)` is the sum over the `ℓ+1` coset matrices,
each with multiplicity one. -/
lemma hecke_first_step {S M : Type*} [AddCommMonoid M] (T : M →+ M)
    (pt : S → AddSubgroup (G ℓ (m + 1)) → M)
    (hT : ∀ s (K : AddSubgroup (G ℓ (m + 1))), Nat.card K < ℓ ^ (m + 1) →
      T (pt s K) = ∑ K' : AddSubgroup (G ℓ (m + 1)),
        if K ≤ K' ∧ Nat.card K' = ℓ * Nat.card K then pt s K' else 0)
    (s : S) :
    T (pt s ⊥) = ∑ i : Option (ZMod ℓ), pt s (lineG ℓ m i) := by
  classical
  have h1 : Nat.card (⊥ : AddSubgroup (G ℓ (m + 1))) < ℓ ^ (m + 1) := by
    rw [AddSubgroup.card_bot]; exact Nat.one_lt_pow (by omega) hℓ.out.one_lt
  rw [hT s ⊥ h1]
  simp only [bot_le, true_and, AddSubgroup.card_bot, mul_one]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun K' : AddSubgroup (G ℓ (m + 1)) => Nat.card K' = ℓ) =
      Finset.univ.image (lineG ℓ m) := by
    ext K
    rw [Finset.mem_filter, Finset.mem_image, card_eq_prime_iff]
    simp [eq_comm]
  rw [hfilt, Finset.sum_image (fun i _ j _ h => lineG_injective ℓ m h)]

lemma ncard_card_eq_prime :
    {K : AddSubgroup (G ℓ (m + 1)) | Nat.card K = ℓ}.ncard = ℓ + 1 := by
  have : {K : AddSubgroup (G ℓ (m + 1)) | Nat.card K = ℓ} = Set.range (lineG ℓ m) := by
    ext K
    rw [Set.mem_setOf_eq, card_eq_prime_iff, Set.mem_range]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ (lineG_injective ℓ m),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

end Torsion

universe u v

open Classical in
/-- **Endpoint.** For a prime `ℓ` and `n = m+1 ≥ 1`, on the torsion model
`G ℓ n = (ℤ/ℓⁿ)² ≅ E[ℓⁿ]` of `HeckeChainDecomposition`:
1. the subgroups of order `ℓ` are exactly the `ℓ+1` subgroups `lineG ℓ m i`,
   `i : Option (ZMod ℓ)`, pairwise distinct (so there are exactly `ℓ+1`);
2. the preimage of `lineG ℓ m i` in `ℤ²` is the row lattice of `ℓ^m · α_i`, where `α_i` are
   the Hecke coset matrices `[[ℓ,0],[0,1]]`, `[[1,b],[0,ℓ]]` of determinant `ℓ`;
3. the diamond shift: `ℓ·(0,1) = (0,ℓ^{e_i}) α_i` with `e_none = 1`, `e_(some b) = 0`;
4. under the moduli description `hT` of `T_ℓ` (the hypothesis of
   `HeckeChainDecomposition.result`), `T_ℓ(pt s ⊥) = ∑_i pt s (lineG ℓ m i)` with every
   coset matrix occurring with multiplicity exactly one. -/
theorem result (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) :
    (∀ K : AddSubgroup (G ℓ (m + 1)), Nat.card K = ℓ ↔ ∃ i, K = lineG ℓ m i) ∧
    Function.Injective (lineG ℓ m) ∧
    {K : AddSubgroup (G ℓ (m + 1)) | Nat.card K = ℓ}.ncard = ℓ + 1 ∧
    (∀ (i : Option (ZMod ℓ)) (w : ℤ × ℤ), w ∈ (lineG ℓ m i).comap (cast2 ℓ m) ↔
      ∃ x y : ℤ, w.1 = (ℓ : ℤ) ^ m * (x * cosetMat ℓ i 0 0 + y * cosetMat ℓ i 1 0) ∧
        w.2 = (ℓ : ℤ) ^ m * (x * cosetMat ℓ i 0 1 + y * cosetMat ℓ i 1 1)) ∧
    (∀ i, (cosetMat ℓ i).det = ℓ) ∧
    (∀ i, Matrix.vecMul ![0, (ℓ : ℤ) ^ diamondExp ℓ i] (cosetMat ℓ i) = ![0, (ℓ : ℤ)]) ∧
    (∀ {S : Type u} {M : Type v} [AddCommMonoid M] (T : M →+ M)
      (pt : S → AddSubgroup (G ℓ (m + 1)) → M),
      (∀ s (K : AddSubgroup (G ℓ (m + 1))), Nat.card K < ℓ ^ (m + 1) →
        T (pt s K) = ∑ K' : AddSubgroup (G ℓ (m + 1)),
          if K ≤ K' ∧ Nat.card K' = ℓ * Nat.card K then pt s K' else 0) →
      ∀ s : S, T (pt s ⊥) = ∑ i : Option (ZMod ℓ), pt s (lineG ℓ m i)) :=
  ⟨card_eq_prime_iff ℓ m, lineG_injective ℓ m, ncard_card_eq_prime ℓ m,
    mem_comap_lineG_iff ℓ m, det_cosetMat ℓ, vecMul_cosetMat_diamond ℓ,
    fun T pt hT s => hecke_first_step ℓ m T pt hT s⟩

end Paper60.IndependentWork.HeckeChainsArithmetic
