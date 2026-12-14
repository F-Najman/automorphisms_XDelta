import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Subgroup.Center

/-! # Fixed points in the presence of a free deck group of order five -/

namespace Paper60.SectionEight.DiamondAction

open MulAction Subgroup

/-- If a group acts with a normal subgroup of order five acting freely, then
an element whose square is central and fixes ten points cannot fix four points. -/
theorem no_four {G X : Type*} [Group G] [Finite G] [MulAction G X]
    (K : Subgroup G) (hn : K.Normal) (hk : Nat.card K = 5)
    (hf : ∀ d ∈ K, d ≠ 1 → ∀ x : X, d • x ≠ x)
    (u : G) (hc : u ^ 2 ∈ center G)
    (h10 : Nat.card (fixedBy X (u ^ 2)) = 10)
    (h4 : Nat.card (fixedBy X u) = 4) : False := by
  have : Finite (fixedBy X u) := Nat.finite_of_card_ne_zero (by omega)
  have : Finite (fixedBy X (u ^ 2)) := Nat.finite_of_card_ne_zero (by omega)
  have orbit_injective (x : X) : Function.Injective (fun d : K => (d : G) • x) := by
    intro d e h
    change (d : G) • x = (e : G) • x at h
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    by_contra hne
    exact hf _ (K.mul_mem (K.inv_mem d.2) e.2) hne x
      (by rw [mul_smul, ← h, inv_smul_smul])
  have centralizing_eq_one {d : G} (hd : d ∈ K) (hdu : Commute d u) : d = 1 := by
    by_contra hne
    have hdo : orderOf d = 5 := by
      have h := (K.orderOf_dvd_natCard hd).trans hk.dvd
      exact ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left
        (fun h => hne (orderOf_eq_one_iff.mp h))
    have hg : zpowers d = K :=
      eq_of_le_of_card_ge (zpowers_le.mpr hd) (by rw [hk, Nat.card_zpowers, hdo])
    have hle : K ≤ centralizer {u} :=
      hg ▸ zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hdu)
    obtain ⟨x⟩ : Nonempty (fixedBy X u) := (Nat.card_pos_iff.mp (by omega)).1
    let orbitMap (a : K) : fixedBy X u :=
      ⟨(a : G) • (x : X), by
        rw [mem_fixedBy, ← mul_smul, ← (mem_centralizer_singleton_iff.mp (hle a.2)).eq,
          mul_smul, mem_fixedBy.mp x.2]⟩
    have h := Nat.card_le_card_of_injective orbitMap (fun _ _ he =>
      orbit_injective (x : X) (congrArg (fun y : fixedBy X u => (y : X)) he))
    omega
  let translate (p : K × fixedBy X u) : fixedBy X (u ^ 2) :=
    ⟨(p.1 : G) • (p.2 : X), by
      have hp := mem_fixedBy.mp p.2.2
      rw [mem_fixedBy, ← mul_smul, ← mem_center_iff.mp hc (p.1 : G), mul_smul, sq,
        mul_smul, hp, hp]⟩
  have translate_injective : Function.Injective translate := by
    rintro ⟨d, x⟩ ⟨e, y⟩ h
    have hxy : (d : G) • (x : X) = (e : G) • (y : X) :=
      congrArg (fun z : fixedBy X (u ^ 2) => (z : X)) h
    let t : K := e⁻¹ * d
    have ht : (t : G) • (x : X) = (y : X) := by
      change ((e : G)⁻¹ * (d : G)) • (x : X) = (y : X)
      rw [mul_smul, hxy, inv_smul_smul]
    have hxu : u⁻¹ • (x : X) = (x : X) := by
      rw [inv_smul_eq_iff, mem_fixedBy.mp x.2]
    have htu : u * (t : G) * u⁻¹ = (t : G) := by
      let conj : K := ⟨u * (t : G) * u⁻¹, hn.conj_mem t t.2 u⟩
      have hconj : (conj : G) • (x : X) = (t : G) • (x : X) := by
        change (u * (t : G) * u⁻¹) • (x : X) = (t : G) • (x : X)
        rw [mul_smul, hxu, mul_smul, ht, mem_fixedBy.mp y.2]
      exact congrArg Subtype.val (orbit_injective (x : X) hconj)
    have ht1 := centralizing_eq_one t.2
      (show Commute (t : G) u from (mul_inv_eq_iff_eq_mul.mp htu).symm)
    have hed : (e : G) = (d : G) := inv_mul_eq_one.mp ht1
    have hde : d = e := Subtype.ext hed.symm
    have hxy' : x = y := Subtype.ext (by rw [ht1, one_smul] at ht; exact ht)
    exact Prod.ext hde hxy'
  have h := Nat.card_le_card_of_injective translate translate_injective
  rw [Nat.card_prod, hk, h4, h10] at h
  omega

end Paper60.SectionEight.DiamondAction
