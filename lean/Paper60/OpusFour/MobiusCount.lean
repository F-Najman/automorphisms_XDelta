import Paper60.OpusFour.Mobius

/-! # The finite stabilizer bound for a set of points (item G1)

For a list `R = a :: b :: c :: rest` of distinct elements of a field, `images R` is the set of
image lists `R.map m` of the Möbius transformations `m` that are finite on `R` and map `R` into
`R` (`MobOn R`). Two such transformations with the same image list act identically on `R`, so
`(images R).ncard` is the number of permutations of `R` induced by Möbius transformations.

`ncard_images_le`: this number is at most `stabCountF R`, the number of ordered triples `t` of
distinct points of `R` whose cross ratios with the other points agree, as a multiset, with those of
`(a, b, c)`. The image list is determined by the images of `a, b, c` (`mob_eq_of_eq_three`), and
these images form such a triple (`cross_mob`).

`Sextics.stabCount` is `stabCountF` on `ZMod p` (`Sextics.stabCount_eq_stabCountF`), so the kernel
counts `Sextics.stab_N` bound the Möbius permutations of the six roots modulo `p`. The transfer to
characteristic zero (item G3) is not done here. -/

namespace Paper60.OpusFour.Mobius

variable {F : Type*} [Field F] [DecidableEq F]

/-- `Sextics.key` over any field. -/
def keyF (R : List F) (t : F × F × F) : List F :=
  (R.filter fun z ↦ z ≠ t.1 ∧ z ≠ t.2.1 ∧ z ≠ t.2.2).map (crossF t.1 t.2.1 t.2.2)

/-- `Sextics.triples` over any field. -/
def triplesF (R : List F) : List (F × F × F) :=
  (R.product (R.product R)).filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- `Sextics.stabCount` over any field. -/
def stabCountF (R : List F) : ℕ :=
  match R with
  | a :: b :: c :: _ => (triplesF R).countP fun t ↦ decide ((keyF R t).Perm (keyF R (a, b, c)))
  | _ => 0

theorem _root_.Paper60.OpusFour.Sextics.stabCount_eq_stabCountF {p : ℕ} [Fact p.Prime]
    (a b c : ZMod p) (rest : List (ZMod p)) :
    Sextics.stabCount (a :: b :: c :: rest) = stabCountF (a :: b :: c :: rest) := rfl

/-- A Möbius transformation that is finite on `R` and maps `R` into `R`. -/
structure MobOn (R : List F) where
  a : F
  b : F
  c : F
  d : F
  det : a * d - b * c ≠ 0
  fin : ∀ z ∈ R, c * z + d ≠ 0
  maps : ∀ z ∈ R, mob a b c d z ∈ R

omit [DecidableEq F] in
theorem mob_inj {a b c d : F} (hdet : a * d - b * c ≠ 0) {z w : F} (hz : c * z + d ≠ 0)
    (hw : c * w + d ≠ 0) (h : mob a b c d z = mob a b c d w) : z = w := by
  have e := mob_sub a b c d z w hz hw
  rw [h, sub_self, eq_comm, div_eq_zero_iff] at e
  rcases e with e | e
  · rcases mul_eq_zero.mp e with e | e
    · exact absurd e hdet
    · exact sub_eq_zero.mp e
  · exact absurd e (mul_ne_zero hz hw)

/-- The image lists of `R` under the Möbius transformations in `MobOn R`. -/
def images (R : List F) : Set (List F) :=
  {L | ∃ m : MobOn R, R.map (mob m.a m.b m.c m.d) = L}

/-- **The number of Möbius permutations of `R` is at most `stabCountF R`.** -/
theorem ncard_images_le (a b c : F) (rest : List F) (hR : (a :: b :: c :: rest).Nodup) :
    (images (a :: b :: c :: rest)).ncard ≤ stabCountF (a :: b :: c :: rest) := by
  have hab : a ≠ b := fun h ↦ by simp [h] at hR
  have hac : a ≠ c := fun h ↦ by simp [h] at hR
  have hbc : b ≠ c := fun h ↦ by simp [h] at hR
  have ha : a ∈ a :: b :: c :: rest := by simp
  have hb : b ∈ a :: b :: c :: rest := by simp
  have hc : c ∈ a :: b :: c :: rest := by simp
  let R := a :: b :: c :: rest
  let P : F × F × F → Bool := fun t ↦ decide ((keyF R t).Perm (keyF R (a, b, c)))
  let T := (triplesF R).filter P
  have hcount : stabCountF R = T.length := by
    change (triplesF R).countP P = T.length
    exact List.countP_eq_length_filter
  let Pt : F × F × F → F → Bool := fun t z ↦ decide (z ≠ t.1 ∧ z ≠ t.2.1 ∧ z ≠ t.2.2)
  let φ : List F → F × F × F := fun L ↦ (L.getD 0 0, L.getD 1 0, L.getD 2 0)
  have hφ (f : F → F) : φ (R.map f) = (f a, f b, f c) := rfl
  -- injectivity of a member of `MobOn R`
  have hinjR (m : MobOn R) : ∀ x ∈ R, ∀ y ∈ R,
      mob m.a m.b m.c m.d x = mob m.a m.b m.c m.d y → x = y :=
    fun x hx y hy h ↦ mob_inj m.det (m.fin x hx) (m.fin y hy) h
  -- the triple of images lies in `T`
  have hmem (m : MobOn R) : φ (R.map (mob m.a m.b m.c m.d)) ∈ (T.toFinset : Set (F × F × F)) := by
    set f := mob m.a m.b m.c m.d with hf
    rw [hφ f, Finset.mem_coe, List.mem_toFinset]
    have hfab : f a ≠ f b := fun h ↦ hab (hinjR m a ha b hb h)
    have hfac : f a ≠ f c := fun h ↦ hac (hinjR m a ha c hc h)
    have hfbc : f b ≠ f c := fun h ↦ hbc (hinjR m b hb c hc h)
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_product.mpr ⟨m.maps a ha,
      List.mem_product.mpr ⟨m.maps b hb, m.maps c hc⟩⟩, by simp [hfab, hfac, hfbc]⟩, ?_⟩
    -- the cross-ratio condition
    have hperm : (R.map f).Perm R := by
      have hnd : (R.map f).Nodup := List.Nodup.map_on (hinjR m) hR
      have hsub : R.map f ⊆ R := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact m.maps x hx
      exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)
    have hcg : ∀ z ∈ R, (Pt (f a, f b, f c) ∘ f) z = Pt (a, b, c) z := by
      intro z hz
      have i (w : F) (hw : w ∈ R) : f z = f w ↔ z = w :=
        ⟨fun h ↦ hinjR m z hz w hw h, fun h ↦ h ▸ rfl⟩
      simp only [Function.comp_apply, Pt, ne_eq, i a ha, i b hb, i c hc]
    have hfil : (R.filter (Pt (f a, f b, f c))).Perm ((R.filter (Pt (a, b, c))).map f) := by
      have h1 := (hperm.filter (Pt (f a, f b, f c))).symm
      rw [List.filter_map, List.filter_congr hcg] at h1
      exact h1
    have hkey : (keyF R (f a, f b, f c)).Perm (keyF R (a, b, c)) := by
      change ((R.filter (Pt (f a, f b, f c))).map (crossF (f a) (f b) (f c))).Perm
        ((R.filter (Pt (a, b, c))).map (crossF a b c))
      refine (hfil.map _).trans ?_
      rw [List.map_map]
      refine List.Perm.of_eq (List.map_congr_left fun z hz ↦ ?_)
      have hz' := List.mem_filter.mp hz
      have hne : z ≠ a ∧ z ≠ b ∧ z ≠ c := by simpa [Pt] using hz'.2
      exact cross_mob m.a m.b m.c m.d m.det (m.fin a ha) (m.fin b hb) (m.fin c hc) (m.fin z hz'.1)
        hne.2.2 (Ne.symm hab)
    simpa [P] using hkey
  -- the image list is determined by the triple
  have hinj : Set.InjOn φ (images R) := by
    rintro L ⟨m, rfl⟩ L' ⟨m', rfl⟩ h
    rw [hφ, hφ] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨e₁, e₂, e₃⟩ := h
    refine List.map_congr_left fun z hz ↦ ?_
    by_cases hza : z = a
    · rw [hza]; exact e₁
    by_cases hzb : z = b
    · rw [hzb]; exact e₂
    by_cases hzc : z = c
    · rw [hzc]; exact e₃
    exact mob_eq_of_eq_three m.a m.b m.c m.d m'.a m'.b m'.c m'.d m.det m'.det
      (m.fin a ha) (m.fin b hb) (m.fin c hc) (m.fin z hz)
      (m'.fin a ha) (m'.fin b hb) (m'.fin c hc) (m'.fin z hz) (Ne.symm hab) hzc e₁ e₂ e₃
      (fun h ↦ hab (hinjR m a ha b hb h)) (fun h ↦ hbc (hinjR m b hb c hc h))
      (fun h ↦ hac (hinjR m a ha c hc h)) (fun h ↦ hzc (hinjR m z hz c hc h))
      (fun h ↦ hzc (hinjR m' z hz c hc h))
  calc (images R).ncard ≤ (T.toFinset : Set (F × F × F)).ncard :=
        Set.ncard_le_ncard_of_injOn φ (by rintro L ⟨m, rfl⟩; exact hmem m) hinj
          (Finset.finite_toSet _)
    _ = T.toFinset.card := Set.ncard_coe_finset _
    _ ≤ T.length := List.toFinset_card_le T
    _ = stabCountF R := hcount.symm

/-! ### The seven sextics of `Sextics`

Modulo `p`, the six roots of the sextic for `X₀(N)` admit at most `stab_N` Möbius
permutations. -/

section SexticBounds

local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 47) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 59) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 107) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 173) := ⟨by norm_num⟩

/-- `X₀(22)`: at most 2 Möbius permutations of the six roots modulo 47. -/
theorem images22 : (images ([10, 14, 28, 29, 42, 43] : List (ZMod 47))).ncard ≤ 2 := by
  have h := ncard_images_le (10 : ZMod 47) 14 28 [29, 42, 43] Sextics.roots_22.1
  rw [← Sextics.stabCount_eq_stabCountF, Sextics.stab_22] at h
  exact h

/-- `X₀(23)`: at most 1 Möbius permutations of the six roots modulo 59. -/
theorem images23 : (images ([2, 7, 9, 15, 34, 44] : List (ZMod 59))).ncard ≤ 1 := by
  have h := ncard_images_le (2 : ZMod 59) 7 9 [15, 34, 44] Sextics.roots_23.1
  rw [← Sextics.stabCount_eq_stabCountF, Sextics.stab_23] at h
  exact h

/-- `X₀(26)`: at most 2 Möbius permutations of the six roots modulo 107. -/
theorem images26 : (images ([4, 16, 27, 41, 47, 87] : List (ZMod 107))).ncard ≤ 2 := by
  have h := ncard_images_le (4 : ZMod 107) 16 27 [41, 47, 87] Sextics.roots_26.1
  rw [← Sextics.stabCount_eq_stabCountF, Sextics.stab_26] at h
  exact h

/-- `X₀(28)`: at most 6 Möbius permutations of the six roots modulo 23. -/
theorem images28 : (images ([5, 6, 7, 16, 17, 18] : List (ZMod 23))).ncard ≤ 6 := by
  have h := ncard_images_le (5 : ZMod 23) 6 7 [16, 17, 18] Sextics.roots_28.1
  rw [← Sextics.stabCount_eq_stabCountF, Sextics.stab_28] at h
  exact h

/-- `X₀(29)`: at most 1 Möbius permutations of the six roots modulo 173. -/
theorem images29 : (images ([4, 47, 48, 66, 112, 169] : List (ZMod 173))).ncard ≤ 1 := by
  have h := ncard_images_le (4 : ZMod 173) 47 48 [66, 112, 169] Sextics.roots_29.1
  rw [← Sextics.stabCount_eq_stabCountF, Sextics.stab_29] at h
  exact h

/-- `X₀(31)`: at most 1 Möbius permutations of the six roots modulo 47. -/
theorem images31 : (images ([8, 14, 25, 30, 35, 40] : List (ZMod 47))).ncard ≤ 1 := by
  have h := ncard_images_le (8 : ZMod 47) 14 25 [30, 35, 40] Sextics.roots_31.1
  rw [← Sextics.stabCount_eq_stabCountF, Sextics.stab_31] at h
  exact h

/-- `X₀(50)`: at most 2 Möbius permutations of the six roots modulo 59. -/
theorem images50 : (images ([7, 9, 17, 46, 49, 53] : List (ZMod 59))).ncard ≤ 2 := by
  have h := ncard_images_le (7 : ZMod 59) 9 17 [46, 49, 53] Sextics.roots_50.1
  rw [← Sextics.stabCount_eq_stabCountF, Sextics.stab_50] at h
  exact h

end SexticBounds

end Paper60.OpusFour.Mobius

#print axioms Paper60.OpusFour.Mobius.ncard_images_le
#print axioms Paper60.OpusFour.Sextics.stabCount_eq_stabCountF
#print axioms Paper60.OpusFour.Mobius.images22
#print axioms Paper60.OpusFour.Mobius.images23
#print axioms Paper60.OpusFour.Mobius.images26
#print axioms Paper60.OpusFour.Mobius.images28
#print axioms Paper60.OpusFour.Mobius.images29
#print axioms Paper60.OpusFour.Mobius.images31
#print axioms Paper60.OpusFour.Mobius.images50
