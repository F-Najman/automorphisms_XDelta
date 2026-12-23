import CheckEightMasks
import Paper60.Levels

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Exact
open Paper60.IndependentWork.GenusEnumeration
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.EvenCharacterTypes
open SectionSeven FullScanSpec FullScanWork FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup TauCeti
open scoped Classical
variable {N : ℕ} [NeZero N]

/-- The mask, order, multiplicity as an exact character kernel, value of B
(needed only for positive multiplicity), and curve genus. -/
structure Row where
  mask : ℕ
  size : ℕ
  mass : ℕ
  score : ℤ
  g : ℕ

/-- Union of the proposed overgroups of relative index p. -/
def coverMask (r : Row) (p : ℕ) : List Row → ℕ
  | [] => 0
  | e :: l => if r.size*p == e.size && r.mask &&& e.mask == r.mask
      then e.mask ||| coverMask r p l else coverMask r p l

def joins (n : ℕ) (ps : List (ℕ × ℕ)) (l : List Row) (r : Row) : Bool :=
  ps.all fun pe =>
    let u := coverMask r pe.1 l
    (unitsL n).all fun x =>
      r.mask.testBit x || !r.mask.testBit (x ^ pe.1 % n) || u.testBit x

/-- Conditions for an exhaustive enumeration of the signed subgroups.
Only prime steps are tested, with no bound on the exponent of the quotient. -/
structure Census (n : ℕ) (l : List Row) : Prop where
  two : 2 ≤ n
  valid : ∀ r ∈ l, validB n r.mask = true
  size : ∀ r ∈ l, r.size = sizeB n r.mask
  nodup : (l.map Row.mask).Nodup
  base : ∃ r ∈ l, r.mask = baseMask n
  signs : ∀ x ∈ List.range n, ((!(baseMask n).testBit x || x == 1) || x == n - 1) = true
  steps : ∃ ps, FacOK n.totient ps ∧ ∀ r ∈ l, joins n ps l r = true

private theorem mem_over {r : Row} {p x : ℕ} {l : List Row} (h : (coverMask r p l).testBit x) :
    ∃ e ∈ l, r.size*p = e.size ∧ r.mask &&& e.mask = r.mask ∧ e.mask.testBit x = true := by
  induction l with
  | nil => simp [coverMask] at h
  | cons e l ih =>
    rw [coverMask] at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, beq_iff_eq] at he
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨e,by simp,he.1,he.2,h⟩
      obtain ⟨f,hf,h⟩ := ih h
      exact ⟨f,List.mem_cons_of_mem _ hf,h⟩
    · obtain ⟨f,hf,h⟩ := ih h
      exact ⟨f,List.mem_cons_of_mem _ hf,h⟩

private theorem prime_step {G : Type} [CommGroup G] [Finite G] (H K : Subgroup G)
    (hlt : H < K) : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ ∃ x ∈ K, x ∉ H ∧ x ^ p ∈ H := by
  obtain ⟨y,hy,hy'⟩ := Set.exists_of_ssubset hlt
  let z := QuotientGroup.mk' H y
  have hn : orderOf z ≠ 1 := fun h => hy' (QuotientGroup.eq_one_iff _ |>.mp
    (orderOf_eq_one_iff.mp h))
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  have hd' := hd.trans ((orderOf_map_dvd (QuotientGroup.mk' H) y).trans
    (orderOf_dvd_natCard y))
  refine ⟨p,hp,hd',y ^ (orderOf z / p),K.pow_mem hy _,?_,?_⟩
  · intro hm
    have hz : z ^ (orderOf z / p) = 1 := by
      unfold z
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hm
    exact (Nat.not_le_of_lt (Nat.div_lt_self (orderOf_pos z) hp.one_lt))
      (orderOf_le_of_pow_eq_one (Nat.div_pos (Nat.le_of_dvd (orderOf_pos z) hd) hp.pos) hz)
  · rw [← pow_mul,Nat.div_mul_cancel hd]
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow]
    exact pow_orderOf_eq_one z

namespace Census
variable {l : List Row} (c : Census N l)
abbrev Index (l : List Row) := {e // e ∈ l}
noncomputable def group (i : Index l) := maskSub i.val.mask (c.valid _ i.property)
theorem card (i : Index l) : Nat.card (group c i) = i.val.size :=
  (card_maskSub _ _).trans (c.size _ i.property).symm

theorem injective : Function.Injective (group c) := by
  intro i j h
  have he := maskSub_injective _ _ h
  exact Subtype.ext (List.inj_on_of_nodup_map c.nodup i.property j.property he)

theorem index (i : Index l) : (group c i).index = N.totient / i.val.size := by
  rw [group,index_maskSub, c.size _ i.property]

theorem step (i : Index l) (K : Subgroup (ZMod N)ˣ) (hlt : group c i < K) :
    ∃ j, group c i < group c j ∧ group c j ≤ K := by
  obtain ⟨p,hp,hd,x,hx,hx',hpow⟩ := prime_step _ _ hlt
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at hd
  obtain ⟨ps,hf,hj⟩ := c.steps
  have hm : p ∈ N.totient.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,(Nat.totient_pos.mpr (NeZero.pos _)).ne'⟩
  rw [hf.primeFactors,List.mem_toFinset,List.mem_map] at hm
  obtain ⟨pe,hpe,he⟩ := hm
  have hhi := hj _ i.property
  unfold joins at hhi
  have hh := List.all_eq_true.mp hhi pe hpe
  let a := (x : ZMod N).val
  have ha : a ∈ unitsL N := Kernel.mem_units.mpr ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime x⟩
  have hh' := List.all_eq_true.mp hh a ha
  have hv : ((x ^ p : (ZMod N)ˣ) : ZMod N).val = a ^ p % N := by
    rw [Units.val_pow_eq_pow_val, ← ZMod.natCast_zmod_val (x : ZMod N), ← Nat.cast_pow,
      ZMod.val_natCast]
  have hp0 := hpow
  rw [group,mem_maskSub,hv] at hpow
  rw [group,mem_maskSub] at hx'
  simp only [he,Bool.or_eq_true] at hh'
  have hu : (coverMask i.val p l).testBit a := by
    refine hh'.resolve_left ?_
    rintro (h | h)
    · exact hx' h
    · simp [hpow] at h
  obtain ⟨e,he',hs,hle,he''⟩ := mem_over hu
  let j : Index l := ⟨e,he'⟩
  have hmj : x ∈ group c j := mem_maskSub.mpr he''
  have hsle : group c i ≤ group c j := (Kernel.le_mask_iff _ _).mpr hle
  have eq : group c i ⊔ Subgroup.zpowers x = group c j := by
    refine Subgroup.eq_of_le_of_card_ge (sup_le hsle (Subgroup.zpowers_le.mpr hmj)) ?_
    rw [card]
    change e.size ≤ _
    rw [← hs, ← card c i]
    apply card_mul_le_card_sup _ x p
    apply pow_not_mem_of_orderCert _ x hp.pos hp0
    intro q hq hqd
    rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hqd,Nat.div_self hp.pos,pow_one]
    exact hx'
  exact ⟨j,lt_of_le_not_ge hsle (fun h => hx' (h hmj)),
    eq ▸ sup_le hlt.le (Subgroup.zpowers_le.mpr hx)⟩

theorem complete (K : Subgroup (ZMod N)ˣ) (hneg : (-1 : (ZMod N)ˣ) ∈ K) :
    ∃ i, group c i = K := by
  obtain ⟨b,hb,hbm⟩ := c.base
  let i : Index l := ⟨b,hb⟩
  have hi : group c i ≤ K := by
    intro u hu
    change u ∈ maskSub b.mask _ at hu
    rw [mem_maskSub,hbm] at hu
    have ht := c.signs (u : ZMod N).val (List.mem_range.mpr (ZMod.val_lt _))
    simp only [Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,hu] at ht
    rcases ht with ((h0 | h1) | h2)
    · exact absurd h0 (by decide)
    · have h : u = 1 := by
        refine Units.ext (ZMod.val_injective N ?_)
        rw [h1, Units.val_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (show 1 < N from c.two)]
      rw [h]; exact K.one_mem
    · have h : u = -1 := by
        obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by have := c.two; omega⟩
        refine Units.ext (ZMod.val_injective _ ?_)
        rw [h2, Units.val_neg, Units.val_one, ZMod.val_neg_one]; rfl
      rw [h]; exact hneg
  suffices ∀ H : Subgroup (ZMod N)ˣ, H ≤ K → ∀ j, group c j = H → ∃ k, group c k = K from
    this _ hi i rfl
  intro H
  induction H using WellFoundedGT.induction with
  | ind H ih =>
    rintro h j rfl
    rcases h.eq_or_lt with he | ht
    · exact ⟨j, he⟩
    obtain ⟨k,hk,hk'⟩ := c.step j K ht
    exact ih _ hk hk' k rfl

#print axioms complete
end Census

end Paper60.OggPort.Scan.Exact
