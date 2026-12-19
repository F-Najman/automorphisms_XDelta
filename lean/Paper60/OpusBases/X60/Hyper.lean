import Paper60.OpusBases.X60.StabData

/-! # The dependent six-sets through the first branch point

`E0` is the set of the 34 six-sets of branch points containing point `0` that are linearly dependent
(they lie in a hyperplane of `{h = 0}`). Exactness (`mem_E0_iff`): a six-set through `0` is dependent
if and only if it lies in `E0`. The dependent ones carry an explicit relation over `K`; every other
increasing six-tuple through `0` has an inverse modulo `𝔭` (`HyperData`).

A realized permutation fixing `0` permutes `E0` (`image_E0`), so it preserves the number of members of
`E0` through each point (`edgeCount_perm`).
-/

namespace Paper60.OpusBases.X60

open Matrix Finset

/-- The reduced matrix modulo `𝔭`. -/
def MP (S : Fin 6 → Fin 12) : Matrix (Fin 6) (Fin 6) (ZMod 1009) := Matrix.of fun a b => PP (S a) b

theorem det_MP (S : Fin 6 → Fin 12) : evalP (MK S).det = (MP S).det := by
  rw [RingHom.map_det]
  congr 1
  ext a b
  exact PP_spec (S a) b

theorem det_MS_ne {S : Fin 6 → Fin 12} (h : (MP S).det ≠ 0) : (MS S).det ≠ 0 := by
  rw [det_MS]
  intro h0
  have : (MK S).det = 0 := evalC_injective (by rw [h0, map_zero])
  exact h (by rw [← det_MP, this, map_zero])

theorem det_MP_ne_of_inv {S : Fin 6 → Fin 12} {N : Matrix (Fin 6) (Fin 6) (ZMod 1009)}
    (h : N * MP S = 1) : (MP S).det ≠ 0 := by
  intro h0
  have := congrArg det h
  rw [det_mul, h0, mul_zero, det_one] at this
  exact absurd this (by decide)

theorem det_MS_eq_zero_of_rel {S : Fin 6 → Fin 12} {c : Fin 6 → K} (hc : c ≠ 0)
    (h : ∀ j, ∑ a, c a * βK (S a) (H6 j) = 0) : (MS S).det = 0 := by
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨fun a => evalC (c a), fun h0 => hc (funext fun a => evalC_injective ?_), ?_⟩
  · simpa using congrFun h0 a
  · funext j
    have := congrArg evalC (h j)
    simp only [map_sum, map_mul, map_zero] at this
    simpa [vecMul, dotProduct, MS, b6, β] using this

/-! ### Dependent sets -/

/-- Six points forming a dependent set. -/
def DepSet (T : Finset (Fin 12)) : Prop :=
  ∃ S : Fin 6 → Fin 12, Function.Injective S ∧ univ.image S = T ∧ (MS S).det = 0

/-- Dependence does not depend on the enumeration. -/
theorem det_eq_zero_iff_of_image {S S' : Fin 6 → Fin 12} (_hS : Function.Injective S)
    (hS' : Function.Injective S') (h : univ.image S = univ.image S') :
    (MS S).det = 0 ↔ (MS S').det = 0 := by
  have hmem (a : Fin 6) : ∃ b, S b = S' a := by
    have : S' a ∈ univ.image S := h ▸ mem_image_of_mem S' (mem_univ a)
    simpa using this
  choose σ hσ using hmem
  have hinj : Function.Injective σ := fun a a' e => hS' (by rw [← hσ, ← hσ, e])
  let e : Equiv.Perm (Fin 6) := Equiv.ofBijective σ hinj.bijective_of_finite
  have hsub : MS S' = (MS S).submatrix e id := by
    ext a b
    simp [MS, e, hσ]
  rw [hsub, det_permute]
  constructor
  · intro h0
    rw [h0, mul_zero]
  · intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exfalso
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h2 | h2 <;> simp [h2] at h1
    · exact h1

theorem DepSet.det {T : Finset (Fin 12)} (hT : DepSet T) {S : Fin 6 → Fin 12}
    (hS : Function.Injective S) (himg : univ.image S = T) : (MS S).det = 0 := by
  obtain ⟨S', hS', himg', hdet⟩ := hT
  exact (det_eq_zero_iff_of_image hS hS' (himg.trans himg'.symm)).mpr hdet

theorem DepSet.image {T : Finset (Fin 12)} (hT : DepSet T) {π : Equiv.Perm (Fin 12)} (hπ : π ∈ R) :
    DepSet (T.image π) := by
  obtain ⟨S, hS, himg, hdet⟩ := hT
  obtain ⟨g, hg⟩ := hπ
  refine ⟨π ∘ S, π.injective.comp hS, by rw [← himg, image_image], ?_⟩
  exact (det_eq_zero_iff_of_realizes hg S).mpr hdet

/-! ### Exactness -/

/-- The 34 dependent six-sets through `0`. -/
def E0 : Finset (Finset (Fin 12)) := (edgeRels.map fun e => univ.image e.1).toFinset

theorem edgeRels_inj : (edgeRels.all fun e => decide (Function.Injective e.1)) = true := by
  decide +kernel

theorem key6_inj {a b c d e a' b' c' d' e' : Fin 12} (h : key6 a b c d e = key6 a' b' c' d' e') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  simp only [key6] at h
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt; have := e.isLt
  have := a'.isLt; have := b'.isLt; have := c'.isLt; have := d'.isLt; have := e'.isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;> omega

theorem eq_of_keyOf {S S' : Fin 6 → Fin 12} (h0 : S 0 = S' 0) (h : keyOf S = keyOf S') : S = S' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := key6_inj h
  funext a
  fin_cases a <;> assumption

/-- Completeness of the two lists. -/
theorem complete (a b c d e : Fin 12) (h₀ : 0 < a) (h₁ : a < b) (h₂ : b < c) (h₃ : c < d)
    (h₄ : d < e) :
    (edgeKeys.contains (key6 a b c d e) || neKeys.contains (key6 a b c d e)) = true := by
  have he := e.isLt
  have hle : (a : ℕ) ≤ 7 := by
    have := Fin.lt_def.mp h₁; have := Fin.lt_def.mp h₂; have := Fin.lt_def.mp h₃
    have := Fin.lt_def.mp h₄; omega
  have hv : (a : ℕ) = 1 ∨ (a : ℕ) = 2 ∨ (a : ℕ) = 3 ∨ (a : ℕ) = 4 ∨ (a : ℕ) = 5 ∨
      (a : ℕ) = 6 ∨ (a : ℕ) = 7 := by
    have := Fin.lt_def.mp h₀
    simp only [Fin.val_zero] at this
    omega
  rcases hv with h | h | h | h | h | h | h
  · obtain rfl : a = 1 := Fin.ext h
    exact complete1 b c d e h₁ h₂ h₃ h₄
  · obtain rfl : a = 2 := Fin.ext h
    exact complete2 b c d e h₁ h₂ h₃ h₄
  · obtain rfl : a = 3 := Fin.ext h
    exact complete3 b c d e h₁ h₂ h₃ h₄
  · obtain rfl : a = 4 := Fin.ext h
    exact complete4 b c d e h₁ h₂ h₃ h₄
  · obtain rfl : a = 5 := Fin.ext h
    exact complete5 b c d e h₁ h₂ h₃ h₄
  · obtain rfl : a = 6 := Fin.ext h
    exact complete6 b c d e h₁ h₂ h₃ h₄
  · obtain rfl : a = 7 := Fin.ext h
    exact complete7 b c d e h₁ h₂ h₃ h₄

theorem mem_E0_of {T : Finset (Fin 12)} (hT : T.card = 6) (h0 : (0 : Fin 12) ∈ T)
    (hd : DepSet T) : T ∈ E0 := by
  set S := T.orderEmbOfFin hT with hSdef
  have hmono : StrictMono S := S.strictMono
  have himg : univ.image (S : Fin 6 → Fin 12) = T := by
    rw [← Finset.coe_inj, coe_image, coe_univ, Set.image_univ]
    exact T.range_orderEmbOfFin hT
  have hS0 : S 0 = 0 := by
    have : S 0 = T.min' ⟨0, h0⟩ := T.orderEmbOfFin_zero hT (by norm_num)
    rw [this]
    exact le_antisymm (T.min'_le 0 h0) (Fin.zero_le _)
  have hc := complete (S 1) (S 2) (S 3) (S 4) (S 5)
    (hS0 ▸ hmono (by decide)) (hmono (by decide)) (hmono (by decide)) (hmono (by decide))
    (hmono (by decide))
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
  rcases hc with hc | hc
  · rw [edgeKeys_eq, List.mem_map] at hc
    obtain ⟨e, he, hek⟩ := hc
    have h0e : e.1 0 = 0 := by
      have := List.all_eq_true.mp edgeRels_zero e he
      simpa using this
    have : e.1 = S := eq_of_keyOf (h0e.trans hS0.symm) hek
    rw [E0, List.mem_toFinset, List.mem_map]
    exact ⟨e, he, by rw [this, himg]⟩
  · rw [neKeys_eq, List.mem_map] at hc
    obtain ⟨e, he, hek⟩ := hc
    have h0e : e.1 0 = 0 := by
      have := List.all_eq_true.mp neCerts_zero e he
      simpa using this
    have hes : e.1 = S := eq_of_keyOf (h0e.trans hS0.symm) hek
    have hinv : e.2 * MP e.1 = 1 := by
      have := List.all_eq_true.mp neCerts_check e he
      simpa [MP] using this
    rw [hes] at hinv
    exact absurd (hd.det S.injective himg) (det_MS_ne (det_MP_ne_of_inv hinv))

theorem of_mem_E0 {T : Finset (Fin 12)} (hT : T ∈ E0) :
    T.card = 6 ∧ (0 : Fin 12) ∈ T ∧ DepSet T := by
  rw [E0, List.mem_toFinset, List.mem_map] at hT
  obtain ⟨e, he, rfl⟩ := hT
  have hinj : Function.Injective e.1 := by
    have := List.all_eq_true.mp edgeRels_inj e he
    simpa using this
  have h0e : e.1 0 = 0 := by
    have := List.all_eq_true.mp edgeRels_zero e he
    simpa using this
  have hrel := List.all_eq_true.mp edgeRels_check e he
  simp only [decide_eq_true_eq] at hrel
  refine ⟨by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin],
    mem_image.mpr ⟨0, mem_univ _, h0e⟩, e.1, hinj, rfl, det_MS_eq_zero_of_rel hrel.1 hrel.2⟩

theorem mem_E0_iff {T : Finset (Fin 12)} :
    T ∈ E0 ↔ T.card = 6 ∧ (0 : Fin 12) ∈ T ∧ DepSet T :=
  ⟨of_mem_E0, fun h => mem_E0_of h.1 h.2.1 h.2.2⟩

/-! ### Invariance -/

theorem image_E0 {π : Equiv.Perm (Fin 12)} (hπ : π ∈ R) (h0 : π 0 = 0) :
    E0.image (fun T => T.image π) = E0 := by
  have hsub : E0.image (fun T => T.image π) ⊆ E0 := by
    intro T' hT'
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hT'
    obtain ⟨hc, h0T, hd⟩ := of_mem_E0 hT
    exact mem_E0_of (by rw [card_image_of_injective _ π.injective, hc])
      (mem_image.mpr ⟨0, h0T, h0⟩) (hd.image hπ)
  have hinj : Function.Injective fun T : Finset (Fin 12) => T.image π :=
    fun T T' h => Finset.image_injective π.injective h
  exact eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ hinj])

/-- The number of members of `E0` through `y`. -/
def edgeCnt (y : Fin 12) : ℕ := (E0.filter fun T => y ∈ T).card

theorem edgeCnt_eq : ∀ y, edgeCnt y = edgeCount y := by
  decide +kernel

theorem edgeCnt_perm {π : Equiv.Perm (Fin 12)} (hπ : π ∈ R) (h0 : π 0 = 0) (y : Fin 12) :
    edgeCnt (π y) = edgeCnt y := by
  have hinj : Function.Injective fun T : Finset (Fin 12) => T.image π :=
    fun T T' h => Finset.image_injective π.injective h
  unfold edgeCnt
  conv_lhs => rw [← image_E0 hπ h0]
  rw [filter_image, card_image_of_injective _ hinj]
  congr 1
  apply filter_congr
  intro T _
  simp [π.injective.eq_iff]

theorem edgeCount_perm {π : Equiv.Perm (Fin 12)} (hπ : π ∈ R) (h0 : π 0 = 0) (y : Fin 12) :
    edgeCount (π y) = edgeCount y := by
  rw [← edgeCnt_eq, ← edgeCnt_eq, edgeCnt_perm hπ h0]

end Paper60.OpusBases.X60
