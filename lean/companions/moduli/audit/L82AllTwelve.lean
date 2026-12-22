import L82Summary
import L82LastOrders

/-! The twelve marked applications of Lemma 8.2, using precisely the two
subgroups of the manuscript in each case. -/
set_option autoImplicit false
namespace Paper60.VerifyAllTwelve
open Paper60.Arithmetic Paper60.Forget Paper60.Lemma82
local notation "Qb" => AlgebraicClosure ℚ
local notation "T1" k:max => NormalizerLean.Table1.Row.subgroup (NormalizerLean.Table1.entries k)

example {κ : CyclotomicField 40 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 40 (T1 16) κ)
    (S : RationalCurve 40 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row40 R S ι
#print axioms Paper60.Lemma82.Summary.row40

example {κ : CyclotomicField 48 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 48 (T1 23) κ)
    (S : RationalCurve 48 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row48 R S ι
#print axioms Paper60.Lemma82.Summary.row48

example {κ : CyclotomicField 60 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 60 (T1 29) κ)
    (S : RationalCurve 60 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row60 R S ι
#print axioms Paper60.Lemma82.Summary.row60

example {κ : CyclotomicField 69 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 69 (T1 32) κ)
    (S : RationalCurve 69 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row69 R S ι
#print axioms Paper60.Lemma82.Summary.row69

example {κ : CyclotomicField 72 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 72 (T1 33) κ)
    (S : RationalCurve 72 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row72a R S ι
#print axioms Paper60.Lemma82.Summary.row72a

example {κ : CyclotomicField 72 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 72 (T1 34) κ)
    (S : RationalCurve 72 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row72b R S ι
#print axioms Paper60.Lemma82.Summary.row72b

example {κ : CyclotomicField 75 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 75 (T1 36) κ)
    (S : RationalCurve 75 (NormalizerLean.Table2.entries 2).subgroup κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion D75_le_Dp R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row75 R S ι
#print axioms Paper60.Lemma82.Summary.row75

example {κ : CyclotomicField 96 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 96 (T1 37) κ)
    (S : RationalCurve 96 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row96 R S ι
#print axioms Paper60.Lemma82.Summary.row96

example {κ : CyclotomicField 120 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 120 (T1 38) κ)
    (S : RationalCurve 120 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row120 R S ι
#print axioms Paper60.Lemma82.Summary.row120

example {κ : CyclotomicField 128 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 128 (T1 39) κ)
    (S : RationalCurve 128 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row128 R S ι
#print axioms Paper60.Lemma82.Summary.row128

example {κ : CyclotomicField 144 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 144 (T1 40) κ)
    (S : RationalCurve 144 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row144 R S ι
#print axioms Paper60.Lemma82.Summary.row144

example {κ : CyclotomicField 192 ℚ →ₐ[ℚ] Qb} (R : RationalCurve 192 (T1 41) κ)
    (S : RationalCurve 192 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion le_top R S ι ∧ ∀ u, MarkedCurve.IsModular ι R u :=
  Summary.row192_full R S ι
#print axioms Paper60.Lemma82.Summary.row192_full

#print CuspTests75
#print Chart75.piece
#print Chart75.probe
#check Paper60.X0Aut.X0_192_full_aut
#check Summary.orders75
#check Summary.orders192
end Paper60.VerifyAllTwelve

#print axioms Paper60.Lemma82.Chart75.lhsId
#print axioms Paper60.Lemma82.Chart75.rhsId
#print axioms Paper60.Lemma82.Chart75.weights
#print axioms Paper60.Lemma82.Chart75.seed
#print axioms Paper60.Lemma82.Chart75.alpha
#print axioms Paper60.Lemma82.Chart75.beta
#print axioms Paper60.Lemma82.Chart75.eig
#print axioms Paper60.Lemma82.Chart75.dia
#print axioms Paper60.Lemma82.Chart75.sign
#print axioms Paper60.Lemma82.Chart75.place
#print axioms Paper60.Lemma82.Chart75.exponent
#print axioms Paper60.Lemma82.Chart75.scale
#print axioms Paper60.Lemma82.Chart75.rightInv
#print axioms Paper60.Lemma82.Chart75.raw
#print axioms Paper60.Lemma82.Chart75.twice
#print axioms Paper60.Lemma82.Chart75.epsilon
#print axioms Paper60.Lemma82.Chart75.p
#print axioms Paper60.Lemma82.Chart75.chi
#print axioms Paper60.Lemma82.Chart75.level
#print axioms Paper60.Lemma82.Chart75.divides
#print axioms Paper60.Lemma82.Chart75.prime
#print axioms Paper60.Lemma82.Chart75.ch
#print axioms Paper60.Lemma82.Chart75.prim
#print axioms Paper60.Lemma82.Chart75.parity
#print axioms Paper60.Lemma82.Chart75.G1
#print axioms Paper60.Lemma82.Chart75.E
#print axioms Paper60.Lemma82.Chart75.leading
#print axioms Paper60.Lemma82.Chart75.series
#print axioms Paper60.Lemma82.Chart75.valZ
#print axioms Paper60.Lemma82.Chart75.dia_E
#print axioms Paper60.Lemma82.Chart75.leadCheck
#print axioms Paper60.Lemma82.Chart75.bern
#print axioms Paper60.Lemma82.Chart75.coeff_E
#print axioms Paper60.Lemma82.Chart75.inv_chi
#print axioms Paper60.Lemma82.Chart75.Kx
#print axioms Paper60.Lemma82.Chart75.Ky
#print axioms Paper60.Lemma82.Chart75.boundary
#print axioms Paper60.Lemma82.Chart75.total
#print axioms Paper60.Lemma82.Chart75.conv
#print axioms Paper60.Lemma82.Chart75.coef
#print axioms Paper60.Lemma82.Chart75.U
#print axioms Paper60.Lemma82.Chart75.V
#print axioms Paper60.Lemma82.Chart75.Valid
#print axioms Paper60.Lemma82.Chart75.boundaries
#print axioms Paper60.Lemma82.Chart75.nAt
#print axioms Paper60.Lemma82.Chart75.checkRaw
#print axioms Paper60.Lemma82.Chart75.checkTwice
#print axioms Paper60.Lemma82.Chart75.checkHalf
#print axioms Paper60.Lemma82.Chart75.sample
#print axioms Paper60.Lemma82.Chart75.chart
#print axioms Paper60.Lemma82.Chart75.atEleven
#print axioms Paper60.Lemma82.Chart75.inverseTest
#print axioms Paper60.Lemma82.Chart75.signTest
#print axioms Paper60.Lemma82.Chart75.product
#print axioms Paper60.Lemma82.Chart75.combination
#print axioms Paper60.Lemma82.Chart75.zeroAt
#print axioms Paper60.Lemma82.Chart75.cuspidal
#print axioms Paper60.Lemma82.Chart75.fc
#print axioms Paper60.Lemma82.Chart75.coe_fc
#print axioms Paper60.Lemma82.Chart75.value
#print axioms Paper60.Lemma82.Chart75.diamond_product
#print axioms Paper60.Lemma82.Chart75.diamond_fc
#print axioms Paper60.Lemma82.Chart75.SX
#print axioms Paper60.Lemma82.Chart75.h1
#print axioms Paper60.Lemma82.Chart75.h0
#print axioms Paper60.Lemma82.Chart75.range_fc
#print axioms Paper60.Lemma82.Chart75.form
#print axioms Paper60.Lemma82.Chart75.res_form
#print axioms Paper60.Lemma82.Chart75.diamond_form
#print axioms Paper60.Lemma82.Chart75.coeff_form
#print axioms Paper60.Lemma82.Chart75.d2
#print axioms Paper60.Lemma82.Chart75.D2
#print axioms Paper60.Lemma82.Chart75.D11
#print axioms Paper60.Lemma82.Chart75.T2
#print axioms Paper60.Lemma82.Chart75.T11
#print axioms Paper60.Lemma82.Chart75.piece
#print axioms Paper60.Lemma82.Chart75.val2
#print axioms Paper60.Lemma82.Chart75.val11
#print axioms Paper60.Lemma82.Chart75.commute
#print axioms Paper60.Lemma82.Chart75.action
#print axioms Paper60.Lemma82.Chart75.D2_piece
#print axioms Paper60.Lemma82.Chart75.D11_piece
#print axioms Paper60.Lemma82.Chart75.pow_D2_piece
#print axioms Paper60.Lemma82.Chart75.cf
#print axioms Paper60.Lemma82.Chart75.cf_apply
#print axioms Paper60.Lemma82.Chart75.cf_heckeH
#print axioms Paper60.Lemma82.Chart75.cf_T2
#print axioms Paper60.Lemma82.Chart75.cf_piece
#print axioms Paper60.Lemma82.Chart75.probe
#print axioms Paper60.Lemma82.Chart75.coordinates
#print axioms Paper60.Lemma82.Chart75.coordinates11
#print axioms Paper60.Lemma82.Chart75.dimension
#print axioms Paper60.Lemma82.Chart75.inverse
#print axioms Paper60.Lemma82.Chart75.recover
#print axioms Paper60.Lemma82.Chart75.detect
#print axioms Paper60.Lemma82.Chart75.independent
#print axioms Paper60.Lemma82.Chart75.span
#print axioms Paper60.Lemma82.Chart75.express
#print axioms Paper60.Lemma82.Chart75.T11_piece
#print axioms Paper60.Lemma82.Chart75.pol
#print axioms Paper60.Lemma82.Chart75.on_plus
#print axioms Paper60.Lemma82.Chart75.on_minus
#print axioms Paper60.Lemma82.Chart75.all_zero
#print axioms Paper60.Lemma82.Chart75.tests
#print axioms Paper60.Lemma82.cuspTests75
#print axioms Paper60.Lemma82.powerSeparates75
#print axioms Paper60.Lemma82.crossVanishes75
#print axioms Paper60.Lemma82.lemma82_75
#print axioms Paper60.Lemma82.baseModular75
#print axioms Paper60.Lemma82.modular_75
#print axioms Paper60.X0Aut.L192.H
#print axioms Paper60.X0Aut.L192.mem_H_iff
#print axioms Paper60.X0Aut.L192.K0
#print axioms Paper60.X0Aut.L192.mem_K0_of
#print axioms Paper60.X0Aut.L192.conj_mem
#print axioms Paper60.X0Aut.L192.Mr_mem_normalizer
#print axioms Paper60.X0Aut.L192.piZ
#print axioms Paper60.X0Aut.L192.ker_piZ_le
#print axioms Paper60.X0Aut.L192.image_K0
#print axioms Paper60.X0Aut.L192.comap_image_K0
#print axioms Paper60.X0Aut.L192.piMr_mem
#print axioms Paper60.X0Aut.L192.gE
#print axioms Paper60.X0Aut.L192.eAut
#print axioms Paper60.X0Aut.L192.eAut_isModular
#print axioms Paper60.X0Aut.L192.eAut_pow_eq_one_iff
#print axioms Paper60.X0Aut.L192.int_entry
#print axioms Paper60.X0Aut.L192.Mr_sq_not_mem
#print axioms Paper60.X0Aut.L192.Mr_cube_not_mem
#print axioms Paper60.X0Aut.L192.orderOf_eAut
#print axioms Paper60.X0Aut.L192.x1
#print axioms Paper60.X0Aut.L192.eAut_x1
#print axioms Paper60.X0Aut.L192.modular_card
#print axioms Paper60.X0Aut.L192.X
#print axioms Paper60.X0Aut.L192.KX
#print axioms Paper60.X0Aut.L192.k_genus
#print axioms Paper60.X0Aut.L192.card_aut_eq_card_fieldAut
#print axioms Paper60.X0Aut.L192.dvd_card_aut
#print axioms Paper60.X0Aut.L192.orders
#print axioms Paper60.X0Aut.L192.possible
#print axioms Paper60.X0Aut.L192.indices
#print axioms Paper60.X0Aut.L192.mem_indices
#print axioms Paper60.X0Aut.L192.signatures
#print axioms Paper60.X0Aut.L192.exclude
#print axioms Paper60.X0Aut.L192.card_aut
#print axioms Paper60.X0Aut.X0_192_full_aut
#print axioms Paper60.Lemma82.baseModular192
#print axioms Paper60.Lemma82.modular_192
#print axioms Paper60.Lemma82.Summary.orders75
#print axioms Paper60.Lemma82.Summary.orders192
