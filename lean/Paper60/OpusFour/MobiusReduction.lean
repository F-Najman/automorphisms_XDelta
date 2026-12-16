import Paper60.OpusFour.MobiusCount

/-! # Transfer of the stabilizer bound through a reduction map (item G3)

Let `ι : A → K` be an injective ring map into a field (for instance the ring of integers of a
number field containing the roots) and `φ : A → F` a ring map to a field (reduction at a prime).
For a list `R` of elements of `A` whose reductions are distinct, `ncard_images_le_reduction`:
the number of Möbius permutations of `ι(R)` over `K` is at most `stabCountF (φ(R))`.

No reduction of Möbius matrices is needed. A Möbius map `σ` permuting `ι(R)` preserves cross
ratios (`cross_mob`); after clearing denominators (`crossF_eq_iff`) these are identities between
elements of `A`, which `φ` carries to the same identities modulo `p`. Distinct reductions keep the
denominators nonzero, so the reduced images of `σ(a), σ(b), σ(c)` form a triple counted by
`stabCountF`, and they determine `σ` on `ι(R)` (`mob_eq_of_eq_three`). -/

namespace Paper60.OpusFour.Mobius

theorem crossF_eq_iff {k : Type*} [Field k] {a b c z a' b' c' z' : k} (h1 : z - c ≠ 0)
    (h2 : b - a ≠ 0) (h1' : z' - c' ≠ 0) (h2' : b' - a' ≠ 0) :
    crossF a b c z = crossF a' b' c' z' ↔
      (z - a) * (b - c) * ((z' - c') * (b' - a')) = (z' - a') * (b' - c') * ((z - c) * (b - a)) := by
  unfold crossF
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero h1' h2')]

variable {A K F : Type*} [CommRing A] [Field K] [Field F] [DecidableEq K] [DecidableEq F]

omit [DecidableEq K] in
/-- **The stabilizer bound through a reduction map.** -/
theorem ncard_images_le_reduction (ι : A →+* K) (hι : Function.Injective ι) (φ : A →+* F)
    (a b c : A) (rest : List A) (hR : ((a :: b :: c :: rest).map φ).Nodup) :
    (images ((a :: b :: c :: rest).map ι)).ncard ≤ stabCountF ((a :: b :: c :: rest).map φ) := by
  classical
  set R : List A := a :: b :: c :: rest with hRdef
  have hφinj : ∀ x ∈ R, ∀ y ∈ R, φ x = φ y → x = y := List.inj_on_of_nodup_map hR
  have ha : a ∈ R := by simp [R]
  have hb : b ∈ R := by simp [R]
  have hc : c ∈ R := by simp [R]
  have hab : φ a ≠ φ b := fun h ↦ by have := hφinj a ha b hb h; subst this; simp [R] at hR
  have hac : φ a ≠ φ c := fun h ↦ by have := hφinj a ha c hc h; subst this; simp [R] at hR
  have hbc : φ b ≠ φ c := fun h ↦ by have := hφinj b hb c hc h; subst this; simp [R] at hR
  -- distinct reductions give distinct points of `K`
  have hιne : ∀ x ∈ R, ∀ y ∈ R, φ x ≠ φ y → ι x - ι y ≠ 0 := fun x _ y _ h e ↦
    h (by rw [hι (sub_eq_zero.mp e)])
  have hφne : ∀ x y : A, φ x ≠ φ y → φ x - φ y ≠ 0 := fun x y h e ↦ h (sub_eq_zero.mp e)
  -- the permutation of `R` induced by a member of `MobOn (R.map ι)`
  have hπ (m : MobOn (R.map ι)) (r : A) (hr : r ∈ R) :
      ∃ s ∈ R, ι s = mob m.a m.b m.c m.d (ι r) := by
    obtain ⟨s, hs, e⟩ := List.mem_map.mp (m.maps (ι r) (List.mem_map_of_mem hr))
    exact ⟨s, hs, e⟩
  let inv : K → A := Function.invFun ι
  have hinv (x : A) : inv (ι x) = x := Function.leftInverse_invFun hι x
  let g : List K → F × F × F := fun L ↦ (φ (inv (L.getD 0 0)), φ (inv (L.getD 1 0)),
    φ (inv (L.getD 2 0)))
  let P : F × F × F → Bool := fun t ↦
    decide ((keyF (R.map φ) t).Perm (keyF (R.map φ) (φ a, φ b, φ c)))
  let T := (triplesF (R.map φ)).filter P
  have hcount : stabCountF (R.map φ) = T.length := by
    change (triplesF (R.map φ)).countP P = T.length
    exact List.countP_eq_length_filter
  -- the key step: for `m`, the reduced triple is counted
  have hmem (m : MobOn (R.map ι)) :
      g ((R.map ι).map (mob m.a m.b m.c m.d)) ∈ (T.toFinset : Set (F × F × F)) := by
    choose π hπR hπe using hπ m
    -- `π` on `R`
    have hfin (r : A) (hr : r ∈ R) : m.c * ι r + m.d ≠ 0 := m.fin (ι r) (List.mem_map_of_mem hr)
    have hπinj : ∀ x (hx : x ∈ R) y (hy : y ∈ R), π x hx = π y hy → x = y := by
      intro x hx y hy h
      apply hι
      apply mob_inj m.det (hfin x hx) (hfin y hy)
      rw [← hπe x hx, ← hπe y hy, h]
    have hgval : g ((R.map ι).map (mob m.a m.b m.c m.d)) =
        (φ (π a ha), φ (π b hb), φ (π c hc)) := by
      change (φ (inv (mob m.a m.b m.c m.d (ι a))), φ (inv (mob m.a m.b m.c m.d (ι b))),
        φ (inv (mob m.a m.b m.c m.d (ι c)))) = _
      rw [← hπe a ha, ← hπe b hb, ← hπe c hc, hinv, hinv, hinv]
    rw [hgval, Finset.mem_coe, List.mem_toFinset]
    -- reductions of the images are distinct
    have hφπ : ∀ x (hx : x ∈ R) y (hy : y ∈ R), φ x ≠ φ y → φ (π x hx) ≠ φ (π y hy) :=
      fun x hx y hy h e ↦ h (by rw [hπinj x hx y hy (hφinj _ (hπR x hx) _ (hπR y hy) e)])
    have h1 := hφπ a ha b hb hab
    have h2 := hφπ a ha c hc hac
    have h3 := hφπ b hb c hc hbc
    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_map_of_mem (hπR a ha), List.mem_product.mpr ⟨List.mem_map_of_mem (hπR b hb),
        List.mem_map_of_mem (hπR c hc)⟩⟩, by simp [h1, h2, h3]⟩, ?_⟩
    -- the reduced cross ratios
    have hcross : ∀ z (hz : z ∈ R), φ z ≠ φ c →
        crossF (φ (π a ha)) (φ (π b hb)) (φ (π c hc)) (φ (π z hz)) =
          crossF (φ a) (φ b) (φ c) (φ z) := by
      intro z hz hzc
      have hK := cross_mob m.a m.b m.c m.d m.det (hfin a ha) (hfin b hb) (hfin c hc) (hfin z hz)
        (fun e ↦ hzc (by rw [hι e])) (fun e ↦ hab (by rw [hι e]))
      rw [← hπe a ha, ← hπe b hb, ← hπe c hc, ← hπe z hz] at hK
      rw [crossF_eq_iff (hιne _ (hπR z hz) _ (hπR c hc) (hφπ z hz c hc hzc))
        (hιne _ (hπR b hb) _ (hπR a ha) (hφπ b hb a ha (Ne.symm hab)))
        (hιne z hz c hc hzc) (hιne b hb a ha (Ne.symm hab))] at hK
      simp only [← map_sub, ← map_mul] at hK
      have hA := congrArg φ (hι hK)
      simp only [map_sub, map_mul] at hA
      rw [crossF_eq_iff (hφne _ _ (hφπ z hz c hc hzc)) (hφne _ _ (hφπ b hb a ha (Ne.symm hab)))
        (hφne _ _ hzc) (hφne _ _ (Ne.symm hab))]
      exact hA
    -- `π` permutes `R`
    let πR : A → A := fun x ↦ if hx : x ∈ R then π x hx else x
    have hπR' : ∀ x (hx : x ∈ R), πR x = π x hx := fun x hx ↦ by simp [πR, hx]
    have hperm : (R.map πR).Perm R := by
      have hnd : (R.map πR).Nodup := by
        refine List.Nodup.map_on (fun x hx y hy e ↦ ?_) (List.Nodup.of_map φ hR)
        rw [hπR' x hx, hπR' y hy] at e
        exact hπinj x hx y hy e
      have hsub : R.map πR ⊆ R := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        rw [hπR' x hx]
        exact hπR x hx
      exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)
    let Pt : F × F × F → F → Bool := fun t z ↦ decide (z ≠ t.1 ∧ z ≠ t.2.1 ∧ z ≠ t.2.2)
    let t' : F × F × F := (φ (π a ha), φ (π b hb), φ (π c hc))
    have hcg : ∀ z ∈ R, ((Pt t' ∘ φ) ∘ πR) z = (Pt (φ a, φ b, φ c) ∘ φ) z := by
      intro z hz
      have i (w : A) (hw : w ∈ R) : φ (π z hz) = φ (π w hw) ↔ φ z = φ w :=
        ⟨fun e ↦ by rw [hπinj z hz w hw (hφinj _ (hπR z hz) _ (hπR w hw) e)],
          fun e ↦ by have := hφinj z hz w hw e; subst this; rfl⟩
      simp only [Function.comp_apply, Pt, t', hπR' z hz, ne_eq, i a ha, i b hb, i c hc]
    have h1 : (R.filter (Pt t' ∘ φ)).Perm ((R.filter (Pt (φ a, φ b, φ c) ∘ φ)).map πR) := by
      have h := (hperm.filter (Pt t' ∘ φ)).symm
      rw [List.filter_map, List.filter_congr hcg] at h
      exact h
    have hkey : (keyF (R.map φ) t').Perm (keyF (R.map φ) (φ a, φ b, φ c)) := by
      change (((R.map φ).filter (Pt t')).map (crossF t'.1 t'.2.1 t'.2.2)).Perm
        (((R.map φ).filter (Pt (φ a, φ b, φ c))).map (crossF (φ a) (φ b) (φ c)))
      rw [List.filter_map, List.filter_map, List.map_map, List.map_map]
      refine (h1.map _).trans ?_
      rw [List.map_map]
      refine List.Perm.of_eq (List.map_congr_left fun z hz ↦ ?_)
      have hz' := List.mem_filter.mp hz
      have hne : φ z ≠ φ a ∧ φ z ≠ φ b ∧ φ z ≠ φ c := by simpa [Pt] using hz'.2
      simp only [Function.comp_apply, hπR' z hz'.1]
      exact hcross z hz'.1 hne.2.2
    simpa [P] using hkey
  -- the image list is determined by the reduced triple
  have fin (m : MobOn (R.map ι)) (x : A) (hx : x ∈ R) : m.c * ι x + m.d ≠ 0 :=
    m.fin (ι x) (List.mem_map_of_mem hx)
  have dist (m : MobOn (R.map ι)) (x : A) (hx : x ∈ R) (y : A) (hy : y ∈ R) (hxy : φ x ≠ φ y) :
      mob m.a m.b m.c m.d (ι x) ≠ mob m.a m.b m.c m.d (ι y) :=
    fun h' ↦ hxy (by rw [hι (mob_inj m.det (fin m x hx) (fin m y hy) h')])
  have hinj : Set.InjOn g (images (R.map ι)) := by
    rintro L ⟨m, rfl⟩ L' ⟨m', rfl⟩ h
    change (φ (inv (mob m.a m.b m.c m.d (ι a))), φ (inv (mob m.a m.b m.c m.d (ι b))),
        φ (inv (mob m.a m.b m.c m.d (ι c)))) =
      (φ (inv (mob m'.a m'.b m'.c m'.d (ι a))), φ (inv (mob m'.a m'.b m'.c m'.d (ι b))),
        φ (inv (mob m'.a m'.b m'.c m'.d (ι c)))) at h
    simp only [Prod.mk.injEq] at h
    have e (x : A) (hx : x ∈ R)
        (hx' : φ (inv (mob m.a m.b m.c m.d (ι x))) = φ (inv (mob m'.a m'.b m'.c m'.d (ι x)))) :
        mob m.a m.b m.c m.d (ι x) = mob m'.a m'.b m'.c m'.d (ι x) := by
      obtain ⟨s, hs, es⟩ := hπ m x hx
      obtain ⟨s', hs', es'⟩ := hπ m' x hx
      rw [← es, ← es', hinv, hinv] at hx'
      rw [← es, ← es', hφinj s hs s' hs' hx']
    have E1 := e a ha h.1
    have E2 := e b hb h.2.1
    have E3 := e c hc h.2.2
    refine List.map_congr_left fun z hz ↦ ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
    by_cases hra : φ r = φ a
    · rw [hφinj r hr a ha hra]; exact E1
    by_cases hrb : φ r = φ b
    · rw [hφinj r hr b hb hrb]; exact E2
    by_cases hrc : φ r = φ c
    · rw [hφinj r hr c hc hrc]; exact E3
    exact mob_eq_of_eq_three m.a m.b m.c m.d m'.a m'.b m'.c m'.d m.det m'.det
      (fin m a ha) (fin m b hb) (fin m c hc) (fin m r hr)
      (fin m' a ha) (fin m' b hb) (fin m' c hc) (fin m' r hr)
      (fun h' ↦ hab (by rw [hι h'])) (fun h' ↦ hrc (by rw [hι h'])) E1 E2 E3
      (dist m a ha b hb hab) (dist m b hb c hc hbc) (dist m a ha c hc hac)
      (dist m r hr c hc hrc) (dist m' r hr c hc hrc)
  calc (images (R.map ι)).ncard ≤ (T.toFinset : Set (F × F × F)).ncard :=
        Set.ncard_le_ncard_of_injOn g (by rintro L ⟨m, rfl⟩; exact hmem m) hinj
          (Finset.finite_toSet _)
    _ = T.toFinset.card := Set.ncard_coe_finset _
    _ ≤ T.length := List.toFinset_card_le T
    _ = stabCountF (R.map φ) := hcount.symm

end Paper60.OpusFour.Mobius

#print axioms Paper60.OpusFour.Mobius.ncard_images_le_reduction
