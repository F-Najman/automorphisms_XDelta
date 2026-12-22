import L82Shared
import L82Bridge

/-! # Lemma 8.2(b): the WHOLE-CM operator as a cut, and a per-field split relative to it

Worker 3, Paper 60.

**Two different kinds of cuts occur in the w3 modules; do not confuse them.**
* The library's `CMOperator` (used here via `cmCut`) cuts out the ENTIRE CM part of `J_Δ(N)`,
  i.e. all CM factors whatever their CM field. At 128 this is the `Q(i)`-part (shared, dim 7)
  plus the `Q(√-2)`-part (dim 6, in `A`): dim 13, too large for Lemma 8.2(b) by itself.
* A per-field cut ("CM by `F`") is NOT in the library. In this module it is obtained as the
  difference of the whole-CM cut and a Frobenius-separated cut `W`; in `L82SharedSep.lean` (the
  route actually used for 128 and 144) per-field cuts are Hecke-kernel cuts `ker T_p`, without
  the CM operator.

The library's `CMOperator` (companions/moduli/CMComparison.lean, selection
`SelectsCM` in CMTate.lean) cuts out the ENTIRE CM part of `J_Δ(N)` (all eigenpackets with a
quadratic self-twist, whatever the CM field). It is central among geometric endomorphisms
(`JacobianPoints.central`). There is no cut for "CM by a given field" in the library.

Here a second central cut `W` (meant to be the part with CM by the field `F'` that is NOT shared)
is produced from an explicit algebraic endomorphism `w` (a Hecke polynomial) by a Tate-level
Frobenius-power separation relative to the CM operator (`FrobSeparatesRel`), generalizing the
argument of `L82Bridge.commute_move_of_powerSeparates` (worker 1). Then

* `Q := CM ∩ (complement of W)` is a central cut (the part with CM by the shared field `F`),
* `Q.other` is covered by the non-CM part and `W`,
* if the non-CM part lies in `J^H` and `W` lies in `A`, nothing below `Q.other` is shared,
* so `SmallShared` follows from a bound on the Tate rank of `A.op * (m - w)`.

The bundled hypothesis is `CMSplit N Δ Δ' k`; the result is `smallShared_of_cmSplit`. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Lemma82

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.OggPort Paper60.OggPort.TateRealization
open Paper60.CMComparison Paper60.SectionThree Paper60.Forget Paper60.Forget.Blocks Paper60.Descent
open scoped TensorProduct

local notation "Qb" => AlgebraicClosure ℚ
local notation "Gal" => (Qb ≃ₐ[ℚ] Qb)

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "EndJ" => AddMonoid.End (JH N Δ)

/-- Frobenius-power separation of `w` relative to `c`: one Galois element `σ` such that every
`ℚ₂`-linear endomorphism of `V₂(J_Δ(N))` commuting with a positive power of `Frob(σ)` and with
`c` commutes with `w`. (With `c = 1` this is the shape of `PowerSeparates`.) -/
def FrobSeparatesRel (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (c w : AddMonoid.End (JH N Δ)) : Prop :=
  ∃ σ : Qb ≃ₐ[ℚ] Qb,
    ∀ (u : Module.End ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH N Δ))) (n : ℕ), 0 < n →
      Commute (frob N Δ 2 σ ^ n) u →
      Commute (extendedAction Δ 2 ℚ_[2] c) u →
      Commute (extendedAction Δ 2 ℚ_[2] w) u

/-- Generalization of `commute_move_of_powerSeparates`: a Frobenius-separated algebraic
endomorphism commutes with every geometric endomorphism. -/
theorem commute_of_frobSeparatesRel (I : PicModel (B Δ)) {c w v : EndJ}
    (hcen : ∀ v, I.fourier.Algebraic v → Commute c v)
    (hw : I.fourier.Algebraic w) (hsep : FrobSeparatesRel N Δ c w)
    (hv : I.fourier.Algebraic v) : Commute v w := by
  obtain ⟨σ, hσ⟩ := hsep
  obtain ⟨D, hD, hcomm⟩ := open_action I v hv
  obtain ⟨n, hn, hmem⟩ := exists_pow_mem_of_isOpen D hD σ
  let F := Module.End.baseChangeHom ℤ_[2] ℚ_[2] (TateModule 2 (JH N Δ))
  have hT : Commute (tateAction Δ 2 v) (JH.tateGaloisRep N Δ 2 (σ ^ n)) :=
    tate_commute_of_equivariant 2 v _ (hcomm ⟨σ ^ n, hmem⟩)
  have hF : Commute (frob N Δ 2 σ ^ n) (extendedAction Δ 2 ℚ_[2] v) := by
    have h := (hT.map F).symm
    rw [map_pow, map_pow] at h
    exact h
  have hC : Commute (extendedAction Δ 2 ℚ_[2] c) (extendedAction Δ 2 ℚ_[2] v) :=
    (hcen v hv).map _
  have hop := hσ _ n hn hF hC
  have hfree : Module.Free ℤ_[2] (TateModule 2 (JH N Δ)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N 2 Δ).2
  apply I.fourier.tate_faithful 2 (hv.mul hw) (hw.mul hv)
  apply LinearMap.baseChangeHom_injective ℤ_[2] (TateModule 2 (JH N Δ)) ℚ_[2]
  change extendedAction Δ 2 ℚ_[2] (v * _) = extendedAction Δ 2 ℚ_[2] (_ * v)
  rw [map_mul, map_mul]
  exact hop.symm.eq

/-- The whole-CM operator as a central cut. -/
def cmCut (I : PicModel (B Δ)) (A : CMOperator Δ) : Cut I where
  op := A.op
  scale := A.scale
  nz := A.nonzero
  alg := I.fourier.eval_algebraic I.all_generators A.evaluation
  square := A.identities.2
  central _ hv :=
    (I.fourier.central (open_action I) A
      (I.fourier.eval_algebraic I.all_generators A.evaluation) hv).eq

/-- A Hecke polynomial `w` which is idempotent up to `m` and Frobenius-separated relative to
the CM operator gives a central cut. -/
def sepCut (I : PicModel (B Δ)) (A : CMOperator Δ) {P : PolynomialAt N} {w : EndJ} {m : ℤ}
    (hm : m ≠ 0) (hw : Evaluates Δ P w) (hsq : w * w = m • w)
    (hsep : FrobSeparatesRel N Δ A.op w) : Cut I where
  op := w
  scale := m
  nz := hm
  alg := I.fourier.eval_algebraic I.all_generators hw
  square := hsq
  central _ hv :=
    (commute_of_frobSeparatesRel I (c := A.op)
      (fun _ hv => I.fourier.central (open_action I) A
        (I.fourier.eval_algebraic I.all_generators A.evaluation) hv)
      (I.fourier.eval_algebraic I.all_generators hw) hsep hv).symm.eq

/-- **The CM splitting hypothesis** for Lemma 8.2(b), all at the level of Hecke operators and
the 2-adic Tate module. There are a CM operator `A` (any; its image is the whole CM part), a
Hecke polynomial `P` with evaluation `w` (meant: `m ×` the projector onto the part with CM by
the non-shared field `F'`), such that
* `w * w = m • w` with `m ≠ 0`;
* `w` is Frobenius-power separated relative to `A.op` (`FrobSeparatesRel`);
* `norm ∘ w = 0`: the image of `w` lies in `A` (the anti-invariant part);
* `complement ∘ (A.scale - A.op) = 0`: the non-CM part lies in `J^H`;
* the Tate rank over `PadicAlgCl 2` of `A.op * (m - w)` (the part with CM by `F`) is `≤ 2 k`. -/
def CMSplit (N : ℕ) [NeZero N] (Δ Δ' : Subgroup (ZMod N)ˣ) (k : ℕ) : Prop :=
  ∃ (A : CMOperator Δ) (P : PolynomialAt N) (w : AddMonoid.End (JH N Δ)) (m : ℤ),
    m ≠ 0 ∧ Evaluates Δ P w ∧ w * w = m • w ∧ FrobSeparatesRel N Δ A.op w ∧
    Images.norm N Δ Δ' * w = 0 ∧
    Images.complement N Δ Δ' * (A.scale • (1 : AddMonoid.End (JH N Δ)) - A.op) = 0 ∧
    Module.finrank (PadicAlgCl 2) (LinearMap.range
      (extendedAction Δ 2 (PadicAlgCl 2) (A.op * (m • (1 : AddMonoid.End (JH N Δ)) - w))))
        ≤ 2 * k

variable {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb}

/-- **Lemma 8.2(b) hypothesis from the CM splitting.** -/
theorem smallShared_of_cmSplit (R : RationalCurve N Δ κ) {k : ℕ} (h : CMSplit N Δ Δ' k)
    (hg : 2 * k < genusFF Qb (B Δ) - 1) : SmallShared R Δ' := by
  obtain ⟨A, P, w, m, hm, hw, hsq, hsep, hW, hnon, hk⟩ := h
  obtain ⟨I, hI, -, -⟩ := exists_factors R Δ'
  let C := cmCut I A
  let W := sepCut I A hm hw hsq hsep
  let Q := C.other.other.meet W.other
  have hQop : Q.op = A.op * (m • (1 : EndJ) - w) := by
    change (A.scale • (1 : EndJ) - (A.scale • (1 : EndJ) - A.op)) * (m • (1 : EndJ) - w) = _
    congr 1
    ext x
    exact sub_sub_cancel (A.scale • x) (A.op x)
  have hcov : Q.other.op.range ≤ C.other.op.range ⊔ W.op.range :=
    le_of_eq (C.other.join_range W)
  have hQ : NoSharedBelow Δ' Q.other :=
    noSharedBelow_of_cover Q.other C.other W hcov hnon hW
  refine smallShared_of_size R hI Q hQ k ?_ hg
  unfold Cut.size
  rw [hQop]
  exact hk

#print axioms commute_of_frobSeparatesRel
#print axioms smallShared_of_cmSplit

end Paper60.Lemma82
