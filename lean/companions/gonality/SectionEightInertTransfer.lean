import SectionEightInert36IResult

/-! # Two old copies from level 72

The two degeneracy maps send the second index t to t and 2t.
On the support of the norm at 23, t is odd. Indeed an even t gives
a compatible copy at 36, where the full trace is zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Inert
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.GenusEnumeration TauCeti HeckeRing.GL2
open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
variable {N : ℕ} [NeZero N]
local instance (G : Subgroup (ZMod N)ˣ) : Fintype (compatibleIndices G) := Fintype.ofFinite _
local instance (χ : (ZMod N)ˣ →* ℂˣ) : Fintype (charIndices N χ) := Fintype.ofFinite _

private theorem sum_norm {p : ℕ} [Fact p.Prime] (H : Subgroup (ZMod N)ˣ) (hp : ¬ p ∣ N) :
    fullTrace H p hp = ∑ v : compatibleIndices H, normAt p v.val := by
  rw [trace_sum, total_norm_sum, ← Fintype.sum_sigma
    (fun i : Σ χ : deltaCharacters H, ↥(charIndices N χ.val) => normAt p i.2.val)]
  exact Fintype.sum_equiv (splitAll H) _ _ fun _ => rfl

private theorem compat (H : Subgroup (ZMod N)ˣ) (v : LRIndex N 2) :
    v ∈ compatibleIndices H ↔ ∀ x ∈ H,
      v.2.χ (ZMod.unitsMap (dvd_of_mul_left_dvd v.1.property) x) = 1 := by
  let χ := v.2.χ.comp (ZMod.unitsMap (dvd_of_mul_left_dvd v.1.property))
  constructor
  · rintro ⟨η,hη⟩
    change χ = η.val at hη
    change ∀ x ∈ H, χ x = 1
    rw [hη]
    exact (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ H _).mp η.property
  · intro h
    exact ⟨⟨χ,(CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ H _).mpr h⟩,rfl⟩

theorem valid72 : validB 72 0x800002800002800002 = true := by decide +kernel
theorem valid144 : validB 144 0x800002800002800002800002800002800002 = true := by decide +kernel
local notation "H36" => maskSub _ Level36I.valid
local notation "H72" => maskSub _ valid72
local notation "H144" => maskSub _ valid144

private theorem down : ∀ x ∈ H36, ∃ y ∈ H72,
    ZMod.unitsMap (by decide : 36 ∣ 72) y = x := by
  have hc : ∀ x : (ZMod 36)ˣ, (0x802802802 : ℕ).testBit (x : ZMod 36).val = true →
      ∃ y : (ZMod 72)ˣ, (0x800002800002800002 : ℕ).testBit (y : ZMod 72).val = true ∧
        ZMod.unitsMap (by decide : 36 ∣ 72) y = x := by decide +kernel
  intro x hx
  obtain ⟨y,hb,hy⟩ := hc x (mem_maskSub.mp hx)
  exact ⟨y,mem_maskSub.mpr hb,hy⟩

private theorem odd (v : compatibleIndices H72) (hn : normAt 23 v.val ≠ 0) :
    ¬ 2 ∣ (v.val.1.val.2 : ℕ) := by
  rcases v with ⟨⟨⟨⟨d,t⟩,h⟩,g⟩,hv⟩
  change (t : ℕ) * d ∣ 72 at h
  intro he
  obtain ⟨a,ha⟩ := (show 2 ∣ (t : ℕ) from he)
  change (t : ℕ) = 2*a at ha
  have ha0 : 0 < a := Nat.pos_of_ne_zero fun hz => t.2.ne' (ha.trans (by rw [hz, mul_zero]))
  have hd : a * (d : ℕ) ∣ 36 := by
    rw [ha, mul_assoc] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  let w : LRIndex 36 2 := ⟨⟨(d,⟨a,ha0⟩),hd⟩,g⟩
  have hw : w ∈ compatibleIndices H36 := by
    apply (compat _ _).mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := down x hx
    change g.χ (((ZMod.unitsMap (dvd_of_mul_left_dvd hd)).comp
      (ZMod.unitsMap (by decide : 36 ∣ 72))) y) = 1
    rw [ZMod.unitsMap_comp]
    exact (compat _ _).mp hv y hy
  have h0 := Level36I.trace_eq
  rw [sum_norm] at h0
  have hl := Finset.single_le_sum (f := fun i : compatibleIndices H36 => normAt 23 i.val)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨w,hw⟩ : compatibleIndices H36))
  exact hn (le_antisymm (hl.trans h0.le) (sq_nonneg _))

private theorem up (x : (ZMod 144)ˣ) (hx : x ∈ H144) :
    ZMod.unitsMap (by decide : 72 ∣ 144) x ∈ H72 := by
  rw [mem_maskSub, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
  have hc : ∀ u : ZMod 144, (0x800002800002800002800002800002800002 : ℕ).testBit u.val = true →
      (0x800002800002800002 : ℕ).testBit (u.val % 72) = true := by decide +kernel
  exact hc x (mem_maskSub.mp hx)

private def raise (k : ℕ+) (hk : (k : ℕ) ∣ 2) (v : LRIndex 72 2) : LRIndex 144 2 :=
  ⟨⟨(v.1.val.1,k*v.1.val.2), by
    change ((k : ℕ) * v.1.val.2) * v.1.val.1 ∣ 2 * 72
    rw [mul_assoc]
    exact Nat.mul_dvd_mul hk v.1.property⟩,v.2⟩

section
variable {G : Subgroup (ZMod 72)ˣ} {J : Subgroup (ZMod 144)ˣ}

private def copy (hu : ∀ x ∈ J, ZMod.unitsMap (by decide : 72 ∣ 144) x ∈ G)
    (k : ℕ+) (hk : (k : ℕ) ∣ 2) (v : compatibleIndices G) :
    compatibleIndices J :=
  ⟨raise k hk v.val, by
    apply (compat _ _).mpr
    intro x hx
    have h := (compat _ _).mp v.property _ (hu x hx)
    change v.val.2.χ (((ZMod.unitsMap (dvd_of_mul_left_dvd v.val.1.property)).comp
      (ZMod.unitsMap (by decide : 72 ∣ 144))) x) = 1 at h
    rw [ZMod.unitsMap_comp] at h
    exact h⟩

private theorem inj (hu : ∀ x ∈ J, ZMod.unitsMap (by decide : 72 ∣ 144) x ∈ G)
    (k : ℕ+) (hk : (k : ℕ) ∣ 2) : Function.Injective (copy hu k hk) := by
  rintro ⟨⟨⟨⟨a,b⟩,h⟩,g⟩,_⟩ ⟨⟨⟨⟨c,d⟩,h'⟩,g'⟩,_⟩ he
  have hh := congrArg Subtype.val he
  simp only [copy, raise, Sigma.mk.inj_iff, Subtype.mk.injEq, Prod.mk.injEq] at hh
  obtain ⟨⟨rfl,heq⟩,hform⟩ := hh
  have : b = d := mul_left_cancel heq
  subst d
  cases eq_of_heq hform
  rfl

/-- The copy with doubled degeneracy index misses the copy with index one
of any nonvanishing Hecke summand. -/
theorem strict_raise {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ 144)
    (hu : ∀ x ∈ J, ZMod.unitsMap (by decide : 72 ∣ 144) x ∈ G)
    (hpos : 0 < fullTrace G p (fun h => hp (h.trans (by decide)))) :
    fullTrace G p (fun h => hp (h.trans (by decide))) < fullTrace J p hp := by
  rw [sum_norm] at hpos
  rw [sum_norm, sum_norm]
  obtain ⟨v,hv⟩ : ∃ v : compatibleIndices G, 0 < normAt p v.val := by
    by_contra! h
    exact hpos.not_ge (Finset.sum_nonpos fun v _ => h v)
  have hd : 1 * (v.val.1.val.1 : ℕ) ∣ 72 := by
    rw [one_mul]
    exact dvd_of_mul_left_dvd v.val.1.property
  let w : compatibleIndices G := ⟨⟨⟨(v.val.1.val.1,1),hd⟩,v.val.2⟩, v.property⟩
  let f := copy hu 2 (by decide)
  let a := copy hu 1 (by decide) w
  have ha : a ∉ Finset.univ.image f := by
    intro h
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp h
    have hh := congrArg (fun z : compatibleIndices J => (z.val.1.val.2 : ℕ)) he
    change 2 * (y.val.1.val.2 : ℕ) = 1 at hh
    omega
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert a (Finset.univ.image f))) (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_insert ha, Finset.sum_image (inj hu 2 (by decide)).injOn]
  exact lt_add_of_pos_left _ hv

end

theorem twice72 : 2 * fullTrace H72 23 (by decide) ≤ fullTrace H144 23 (by decide) := by
  rw [sum_norm, sum_norm, two_mul]
  let S := Finset.univ.filter fun v : compatibleIndices H72 => ¬ 2 ∣ (v.val.1.val.2 : ℕ)
  let f := copy up 1 (by decide)
  let g := copy up 2 (by decide)
  have hd : Disjoint (S.image f) (S.image g) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hz'
    have h := congrArg (fun v : compatibleIndices H144 => (v.val.1.val.2 : ℕ)) he
    change 2 * (y.val.1.val.2 : ℕ) = 1 * (x.val.1.val.2 : ℕ) at h
    rw [one_mul] at h
    exact (Finset.mem_filter.mp hx).2 ⟨_,h.symm⟩
  have hsum : ∑ v ∈ S, normAt 23 v.val = ∑ v : compatibleIndices H72, normAt 23 v.val :=
    Finset.sum_filter_of_ne fun v _ => odd v
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (S.image f ∪ S.image g)) (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_union hd, Finset.sum_image (inj up 1 (by decide)).injOn,
    Finset.sum_image (inj up 2 (by decide)).injOn, ← hsum]
  exact le_rfl

#print axioms strict_raise
#print axioms twice72
end
end Paper60.OggPort.Scan.Inert
