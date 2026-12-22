import MarkedAgreement
import CheckProposition91

/-! The automorphism groups in Proposition 9.1 on marked rational models. -/

set_option autoImplicit false

namespace Paper60.Marked91

open AlgebraicCurve ModularCurve Paper60.OggPort
open Paper60.Level63.Arithmetic
open Paper60.MarkedCurve

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Y" => xHFunctionFieldBar 63 ⊤
local notation "π" => fourierForget 63 (Δ := delta63) (Δ' := ⊤) le_top

variable {κ : CyclotomicField 63 ℚ →ₐ[ℚ] Qbar}
  (R : Paper60.Arithmetic.RationalCurve 63 delta63 κ)
  (S : Paper60.Arithmetic.RationalCurve 63 ⊤ κ)
  (ι : Qbar →ₐ[ℚ] ℂ)

local notation "GX" => SectionThree.CurveAut R
local notation "GY" => SectionThree.CurveAut S

/-- Descend a marked geometric automorphism by restricting its action on the Fourier field. -/
def restrict : GX →* GY :=
  (pushMulEquiv S).symm.toMonoidHom.comp
    ((Paper60.Level63.Arithmetic.restrict ι).comp (pushMulEquiv R).toMonoidHom)

theorem restrict_surjective : Function.Surjective (restrict R S ι) :=
  (pushMulEquiv S).symm.surjective.comp
    ((Paper60.Level63.Arithmetic.restrict_surjective ι).comp (pushMulEquiv R).surjective)

/-- Descending to a given automorphism is equivalent to commutativity on pullbacks. -/
theorem restrict_eq_iff (u : GX) (v : GY) :
    restrict R S ι u = v ↔
      ∀ f : Y, SectionThree.pull R u (π f) = π (SectionThree.pull S v f) := by
  let r := Paper60.Level63.Arithmetic.restrict ι
  constructor
  · intro h
    have h' : r ((SectionThree.pull R u)⁻¹) = (SectionThree.pull S v)⁻¹ := by
      change r (pushMulEquiv R u) = pushMulEquiv S v
      rw [← h]
      exact ((pushMulEquiv S).apply_symm_apply _).symm
    rw [map_inv, inv_inj] at h'
    exact (Paper60.Level63.Arithmetic.restrict_eq_iff ι _ _).mp h'
  · intro h
    have h' := (Paper60.Level63.Arithmetic.restrict_eq_iff ι _ _).mpr h
    apply (pushMulEquiv S).injective
    change (pushMulEquiv S) ((pushMulEquiv S).symm (r ((SectionThree.pull R u)⁻¹))) =
      (SectionThree.pull S v)⁻¹
    rw [MulEquiv.apply_symm_apply, map_inv, h']

theorem restrict_apply (u : GX) (f : Y) :
    SectionThree.pull R u (π f) =
      π (SectionThree.pull S (restrict R S ι u) f) :=
  (restrict_eq_iff R S ι u _).mp rfl f

theorem restrict_independent (ι' : Qbar →ₐ[ℚ] ℂ) : restrict R S ι = restrict R S ι' :=
  MonoidHom.ext fun u => (restrict_eq_iff R S ι u _).mpr (restrict_apply R S ι' u)

theorem card_lifts (v : GY) :
    Nat.card {u : GX // ∀ f : Y, SectionThree.pull R u (π f) = π (SectionThree.pull S v f)} =
      2 :=
  (Nat.card_congr ((SectionThree.pullEquiv R).subtypeEquiv
    (fun _ => Iff.rfl))).trans (Paper60.Level63.Arithmetic.card_lifts (SectionThree.pull S v))

variable (d : (ZMod 63)ˣ)
local notation "δ" => SectionThree.diamond R d

theorem push_diamond : pushMulEquiv R δ = diamondAutHBar 63 delta63 d := by
  rw [diamond_eq, MulEquiv.apply_symm_apply]
  rfl

theorem orderOf_diamond (hd : d ∉ delta63) : orderOf δ = 2 := by
  rw [← (pushMulEquiv R).orderOf_eq, push_diamond]
  exact Paper60.Level63.HeckeTate.orderOf_diamondAutHBar d hd

theorem central_diamond (u : GX) : Commute u δ := by
  apply (pushMulEquiv R).injective
  simp only [map_mul, push_diamond]
  exact (Paper60.Level63.HeckeTate.central_diamondAutHBar d (pushMulEquiv R u)).eq

instance diamond_normal : (Subgroup.zpowers δ).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr
    (Subgroup.mem_center_iff.mpr fun u => (central_diamond R d u).eq))

theorem ker_restrict (hd : d ∉ delta63) : (restrict R S ι).ker = Subgroup.zpowers δ := by
  ext u
  have he : u ∈ (restrict R S ι).ker ↔
      pushMulEquiv R u ∈ (Paper60.Level63.Arithmetic.restrict ι).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    change (pushMulEquiv S).symm (Paper60.Level63.Arithmetic.restrict ι (pushMulEquiv R u)) =
      1 ↔ _
    exact map_eq_one_iff _ (pushMulEquiv S).symm.injective
  rw [he, Paper60.Level63.Arithmetic.ker_restrict ι d hd, ← push_diamond R d,
    Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
  exact exists_congr fun i => by rw [← map_zpow, (pushMulEquiv R).injective.eq_iff]

/-- Restriction realizes the quotient of the marked cover group by its diamond involution. -/
def quotientEquiv (hd : d ∉ delta63) : (GX ⧸ Subgroup.zpowers δ) ≃* GY :=
  (QuotientGroup.quotientMulEquivOfEq (ker_restrict R S ι d hd).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (restrict R S ι) (restrict_surjective R S ι))

theorem quotientEquiv_mk (hd : d ∉ delta63) (u : GX) :
    quotientEquiv R S ι d hd (QuotientGroup.mk u) = restrict R S ι u := by
  rfl

theorem quotientEquiv_apply (hd : d ∉ delta63) (u : GX) (f : Y) :
    SectionThree.pull R u (π f) =
      π (SectionThree.pull S (quotientEquiv R S ι d hd (QuotientGroup.mk u)) f) := by
  rw [quotientEquiv_mk]
  exact restrict_apply R S ι u f

theorem base_structure : Nonempty (GY ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) :=
  ⟨(pushMulEquiv S).trans Paper60.Level63.Arithmetic.base_structure.some⟩

include S in
theorem quotient_structure (hd : d ∉ delta63) :
    Nonempty ((GX ⧸ Subgroup.zpowers δ) ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) :=
  ⟨(quotientEquiv R S IsAlgClosed.lift d hd).trans (base_structure S).some⟩

theorem card_X : Nat.card GX = 96 :=
  (card_aut R).trans Paper60.Level63.Arithmetic.card_X

theorem card_Y : Nat.card GY = 48 :=
  (card_aut S).trans Paper60.Level63.Arithmetic.card_Y

theorem modular_X : Nat.card {u : GX // IsModular ι R u} = 48 :=
  (card_modular ι R).trans (Paper60.Level63.Arithmetic.modular_X ι)

theorem nonmodular_X : Nat.card {u : GX // ¬ IsModular ι R u} = 48 :=
  (card_nonmodular ι R).trans (Paper60.Level63.Arithmetic.nonmodular_X ι)

theorem modular_Y : Nat.card {v : GY // IsModular ι S v} = 24 :=
  (card_modular ι S).trans (Paper60.Level63.Arithmetic.modular_Y ι)

theorem nonmodular_Y : Nat.card {v : GY // ¬ IsModular ι S v} = 24 :=
  (card_nonmodular ι S).trans (Paper60.Level63.Arithmetic.nonmodular_Y ι)

/-- The group conclusions of Proposition 9.1 for any two marked models. -/
theorem proposition91_groups (hd : d ∉ delta63) :
    orderOf δ = 2 ∧ (∀ u : GX, Commute u δ) ∧
    (restrict R S ι).ker = Subgroup.zpowers δ ∧
    Function.Surjective (restrict R S ι) ∧
    (∀ v : GY, Nat.card {u : GX // ∀ f : Y,
      SectionThree.pull R u (π f) = π (SectionThree.pull S v f)} = 2) ∧
    (∃ e : (GX ⧸ Subgroup.zpowers δ) ≃* GY, ∀ (u : GX) (f : Y),
      SectionThree.pull R u (π f) =
        π (SectionThree.pull S (e (QuotientGroup.mk u)) f)) ∧
    Nonempty ((GX ⧸ Subgroup.zpowers δ) ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) ∧
    Nonempty (GY ≃* (Equiv.Perm (Fin 4) × Multiplicative (ZMod 2))) ∧
    Nat.card GX = 96 ∧ Nat.card GY = 48 ∧
    Nat.card {u : GX // IsModular ι R u} = 48 ∧
    Nat.card {u : GX // ¬ IsModular ι R u} = 48 ∧
    Nat.card {v : GY // IsModular ι S v} = 24 ∧
    Nat.card {v : GY // ¬ IsModular ι S v} = 24 :=
  ⟨orderOf_diamond R d hd, central_diamond R d, ker_restrict R S ι d hd,
    restrict_surjective R S ι, card_lifts R S,
    ⟨quotientEquiv R S ι d hd, quotientEquiv_apply R S ι d hd⟩,
    quotient_structure R S d hd, base_structure S, card_X R, card_Y S,
    modular_X R ι, nonmodular_X R ι, modular_Y S ι, nonmodular_Y S ι⟩

#print axioms restrict_eq_iff
#print axioms restrict_independent
#print axioms quotientEquiv_mk
#print axioms proposition91_groups

end
end Paper60.Marked91
