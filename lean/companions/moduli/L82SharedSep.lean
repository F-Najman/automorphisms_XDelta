import L82SharedCM
import Paper60.OpusFour.Separation

/-! # Lemma 8.2(b): per-field cuts from two Frobenius separations (no CM operator)

Worker 3, Paper 60. At N = 128 and N = 144 the geometric decomposition of `J_Δ(N)`
(Magma, w3/magma/cmdims.log, heckepoly*.log) is

* N = 128: non-CM (dim 4, in `J^H`) ⊕ CM by `Q(i)` (dim 7, shared) ⊕ CM by `Q(√-2)` (dim 6, in `A`);
* N = 144: non-CM (dim 9, in `J^H`) ⊕ CM by `Q(√-3)` (dim 8, shared) ⊕ CM by `Q(i)` (dim 8, in `A`).

Each CM part is the kernel of a single Hecke operator `T_p` with `p` inert in its CM field and
`a_p ≠ 0` on everything else: `ker T_3` = `Q(i)`-part and `ker T_5` = `Q(√-2)`-part at 128;
`ker T_5` = `Q(√-3)`-part and `ker T_19` = `Q(i)`-part at 144. The projector onto `ker T_p` is an
integral Hecke polynomial `w` (up to the scalar `m`). It is central among geometric endomorphisms
as soon as it is separated by powers of Frobenius at `p` (`QuadSeparates`): on `ker T_p` the
Eichler–Shimura relation gives `Frob² = -p⟨p⟩ = ±p`, so `Frob⁴ = p²`, while on the complement
`Frob²` is a root of quadratics `X² + aX + p²` with `p ∤ a`, none of whose roots has a power equal
to the same power of `p` (`Row72Hecke.Normality.not_pow_eq_prime_pow`).

Main results:
* `commute_of_quadT` (linear algebra), `frobSeparatesRel_of_quadSeparates` (Tate level);
* `smallShared_of_heckeSplit`: Lemma 8.2(b) hypothesis `SmallShared` from `HeckeSplit`. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Lemma82

open Polynomial
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.OggPort Paper60.OggPort.TateRealization
open Paper60.CMComparison Paper60.SectionThree Paper60.Forget Paper60.Forget.Blocks Paper60.Descent
open Paper60.OggHecke Paper60.OggHecke.TateComparison
open Paper60.Row48Hecke.Normality Paper60.Row72Hecke.Normality
open scoped TensorProduct

/-! ### Linear algebra -/

/-- `X² + a X + p²`. -/
def quadT (K : Type*) [Field K] (p : ℕ) (a : ℤ) : K[X] :=
  X ^ 2 + C (a : K) * X + C ((p : K) ^ 2)

theorem isCoprime_quadT (K : Type*) [Field K] [CharZero K] (p : ℕ) (hp : 0 < p) (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) {n : ℕ} (hn : 0 < n) :
    IsCoprime (quadT K p a) (X ^ n - C ((p : K) ^ n)) := by
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun t ↦ ?_
  by_cases ht : aeval t (quadT K p a) = 0
  · right
    have ht' : t ^ 2 + (a : L) * t + (p : L) ^ 2 = 0 := by
      simpa [quadT] using ht
    simp only [map_sub, map_pow, aeval_X, map_natCast]
    exact sub_ne_zero.mpr fun h ↦
      Paper60.Row72Hecke.Normality.not_pow_eq_prime_pow p hp a ha hn h ht'
  · left
    exact ht

theorem isCoprime_prod_quadT (K : Type*) [Field K] [CharZero K] (p : ℕ) (hp : 0 < p)
    (as : List ℤ) (has : ∀ a ∈ as, ¬ (p : ℤ) ∣ a) {n : ℕ} (hn : 0 < n) :
    IsCoprime (as.map (quadT K p)).prod (X ^ n - C ((p : K) ^ n)) := by
  induction as with
  | nil => exact isCoprime_one_left
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons]
    exact (isCoprime_quadT K p hp a (has a (by simp)) hn).mul_left
      (ih fun c hc ↦ has c (List.mem_cons_of_mem _ hc))

section LinAlg
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **Separation by Frobenius powers.** If `ε² = 1`, `G` commutes with `ε`, `G⁴ = p²` on
`ε = -1`, and `∏ quadT p a` kills `G²` on `ε = 1` (with `p ∤ a`), then every endomorphism
commuting with a positive power of `G` commutes with `ε`. -/
theorem commute_of_quadT (p : ℕ) (hp : 0 < p) (as : List ℤ) (has : ∀ a ∈ as, ¬ (p : ℤ) ∣ a)
    (G ε u : Module.End K V) (hGε : Commute G ε) (hε : ε ^ 2 = 1)
    (hminus : ∀ x, ε x = -x → aeval (G ^ 2) (X ^ 2 - C ((p : K) ^ 2)) x = 0)
    (hplus : ∀ x, ε x = x → aeval (G ^ 2) (as.map (quadT K p)).prod x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u ε := by
  set W : Module.End K V := G ^ 2 with hW
  have hWε : Commute W ε := hGε.pow_left 2
  have h2k : 0 < 2 * k := by omega
  obtain ⟨α, β, hab⟩ := isCoprime_prod_quadT K p hp as has h2k
  let P : Module.End K V := aeval W (X ^ (2 * k) - C ((p : K) ^ (2 * k)))
  have hPε : Commute P ε := (commute_aeval hWε.symm _).symm
  refine Paper60.Row48Hecke.Normality.commute_of_separating ε u P (aeval W β) two_ne_zero hε hPε
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ : (X ^ 2 - C ((p : K) ^ 2)) ∣ X ^ (2 * k) - C ((p : K) ^ (2 * k)) := by
      rw [show (X : K[X]) ^ (2 * k) = (X ^ 2) ^ k from pow_mul _ _ _,
        show C ((p : K) ^ (2 * k)) = (C ((p : K) ^ 2)) ^ k by rw [← C_pow, ← pow_mul]]
      exact sub_dvd_pow_sub_pow _ _ _
    change aeval W (X ^ (2 * k) - C ((p : K) ^ (2 * k))) x = 0
    rw [hM, mul_comm, map_mul, mul_apply_eq_comp, hminus x hx, map_zero]
  · intro x hx
    have e := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, hplus x hx, map_zero, zero_add, one_apply_eq_self] at e
    exact e
  · have hP : P = aeval (G ^ k) (X ^ 4 - C ((p : K) ^ (2 * k))) := by
      simp only [P, map_sub, aeval_X_pow, aeval_C, hW, ← pow_mul]
      congr 2
      ring_nf
    rw [hP]
    exact commute_aeval hu _

end LinAlg

/-! ### Galois equivariance of Hecke polynomials -/

local notation "Qb" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "EndJ" => AddMonoid.End (JH N Δ)

theorem evaluates_galois {P : PolynomialAt N} {w : EndJ} (hw : Evaluates Δ P w)
    (σ : Qb ≃ₐ[ℚ] Qb) (x : JH N Δ) : w (σ • x) = σ • w x := by
  induction hw with
  | constant m =>
    change m • (σ • x) = σ • (m • x)
    rw [smul_comm]
  | @add A₁ B₁ u v _ _ hu hv =>
    change u (σ • x) + v (σ • x) = σ • (u x + v x)
    rw [hu, hv, smul_add]
  | @step A₁ u j _ hu =>
    change generator Δ j (u (σ • x)) = σ • generator Δ j (u x)
    rw [hu]
    exact (galois_smul_genOpH_comm N Δ ∅ σ _ _).symm

theorem evaluates_frob_commute {P : PolynomialAt N} {w : EndJ} (hw : Evaluates Δ P w)
    (σ : Qb ≃ₐ[ℚ] Qb) : Commute (frob N Δ 2 σ) (extendedAction Δ 2 ℚ_[2] w) := by
  have hT : Commute (tateAction Δ 2 w) (JH.tateGaloisRep N Δ 2 σ) :=
    tate_commute_of_equivariant 2 w σ (evaluates_galois hw σ)
  exact (hT.map (Module.End.baseChangeHom ℤ_[2] ℚ_[2] (TateModule 2 (JH N Δ)))).symm

/-! ### Tate-level separation hypothesis -/

/-- **Tate-level separation of `w` by Frobenius at `p`.** For some Galois element `σ`
(a Frobenius at `p`), on `V₂(J_Δ(N))`: `Frob(σ)⁴ = p²` on the eigenspace `w = m`, and
`∏_{a ∈ as} (Frob(σ)⁴ + a Frob(σ)² + p²) = 0` on the kernel of `w`. -/
def QuadSeparates (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (w : AddMonoid.End (JH N Δ))
    (m : ℤ) (p : ℕ) (as : List ℤ) : Prop :=
  ∃ σ : Qb ≃ₐ[ℚ] Qb,
    (∀ x, extendedAction Δ 2 ℚ_[2] w x = (m : ℚ_[2]) • x →
      aeval (frob N Δ 2 σ ^ 2) (X ^ 2 - C ((p : ℚ_[2]) ^ 2)) x = 0) ∧
    (∀ x, extendedAction Δ 2 ℚ_[2] w x = 0 →
      aeval (frob N Δ 2 σ ^ 2) (as.map (quadT ℚ_[2] p)).prod x = 0)

theorem frobSeparatesRel_of_quadSeparates (c : EndJ) {P : PolynomialAt N} {w : EndJ} {m : ℤ}
    (hm : m ≠ 0) (hw : Evaluates Δ P w) (hsq : w * w = m • w) {p : ℕ} (hp : 0 < p)
    {as : List ℤ} (has : ∀ a ∈ as, ¬ (p : ℤ) ∣ a) (h : QuadSeparates N Δ w m p as) :
    FrobSeparatesRel N Δ c w := by
  obtain ⟨σ, hminus, hplus⟩ := h
  refine ⟨σ, fun u n hn hu _ => ?_⟩
  let e := extendedAction Δ 2 ℚ_[2] w
  have hmQ : (m : ℚ_[2]) ≠ 0 := by exact_mod_cast hm
  let t : ℚ_[2] := 2 / m
  have hee : e * e = (m : ℚ_[2]) • e := by
    have := congrArg (extendedAction Δ 2 ℚ_[2]) hsq
    rw [map_mul, map_zsmul] at this
    rw [this]
    exact (Int.cast_smul_eq_zsmul ℚ_[2] m e).symm
  let ε : Module.End ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] TateModule 2 (JH N Δ)) := 1 - t • e
  have htm : t * m = 2 := by
    simp only [t]
    field_simp
  have hε2 : ε ^ 2 = 1 := by
    simp only [ε, pow_two, sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, hee,
      smul_smul]
    rw [show t * t * (m : ℚ_[2]) = 2 * t by rw [mul_assoc, htm, mul_comm], mul_smul, two_smul]
    abel
  have hGε : Commute (frob N Δ 2 σ) ε :=
    (Commute.one_right _).sub_right ((evaluates_frob_commute hw σ).smul_right t)
  have hmin : ∀ x, ε x = -x → e x = (m : ℚ_[2]) • x := by
    intro x hx
    have h1 : t • e x = (2 : ℚ_[2]) • x := by
      have h0 : x - t • e x = -x := hx
      calc t • e x = x - (x - t • e x) := (sub_sub_cancel x _).symm
        _ = x - -x := by rw [h0]
        _ = (2 : ℚ_[2]) • x := by rw [sub_neg_eq_add, two_smul]
    have h2 := congrArg (fun y => (m / 2 : ℚ_[2]) • y) h1
    simp only [smul_smul] at h2
    rw [show (m / 2 : ℚ_[2]) * t = 1 by simp only [t]; field_simp,
      show (m / 2 : ℚ_[2]) * 2 = m by field_simp, one_smul] at h2
    exact h2
  have hplus' : ∀ x, ε x = x → e x = 0 := by
    intro x hx
    have h1 : t • e x = 0 := by
      have : x - t • e x = x := hx
      rw [sub_eq_self] at this
      exact this
    rcases smul_eq_zero.mp h1 with h | h
    · exact absurd h (by simp only [t]; exact div_ne_zero two_ne_zero hmQ)
    · exact h
  have hu' : Commute u (frob N Δ 2 σ ^ n) := hu.symm
  have hcomm := commute_of_quadT p hp as has (frob N Δ 2 σ) ε u hGε hε2
    (fun x hx => hminus x (hmin x hx)) (fun x hx => hplus x (hplus' x hx)) hn hu'
  -- `e = t⁻¹ • (1 - ε)`
  have he : e = t⁻¹ • (1 - ε) := by
    simp only [ε, sub_sub_cancel, smul_smul]
    rw [inv_mul_cancel₀ (by simp only [t]; exact div_ne_zero two_ne_zero hmQ), one_smul]
  change Commute e u
  rw [he]
  exact (((Commute.one_left u).sub_left hcomm.symm).smul_left t⁻¹)

/-! ### Two Frobenius-separated cuts -/

/-- A Hecke polynomial `w`, idempotent up to `m` and Frobenius separated, is a central cut. -/
def sepCut1 (I : PicModel (B Δ)) {P : PolynomialAt N} {w : EndJ} {m : ℤ}
    (hm : m ≠ 0) (hw : Evaluates Δ P w) (hsq : w * w = m • w)
    (hsep : FrobSeparatesRel N Δ 1 w) : Cut I where
  op := w
  scale := m
  nz := hm
  alg := I.fourier.eval_algebraic I.all_generators hw
  square := hsq
  central _ hv :=
    (commute_of_frobSeparatesRel I (c := 1) (fun _ _ => Commute.one_left _)
      (I.fourier.eval_algebraic I.all_generators hw) hsep hv).symm.eq

/-- **The Hecke splitting hypothesis** for Lemma 8.2(b): two integral Hecke polynomials `w₁`
(meant: `m₁ ×` the projector onto the part with CM by the shared field `F`) and `w₂` (meant:
`m₂ ×` the projector onto the part with CM by the other field `F'`), both idempotent up to their
scalars and Frobenius separated, such that the image of `w₂` lies in `A` (`norm ∘ w₂ = 0`), the
common kernel of `w₁` and `w₂` (the non-CM part) lies in `J^H`
(`complement ∘ (m₁ - w₁)(m₂ - w₂) = 0`), and the Tate rank of `w₁` is at most `2 k`. -/
def HeckeSplit (N : ℕ) [NeZero N] (Δ Δ' : Subgroup (ZMod N)ˣ) (k : ℕ) : Prop :=
  ∃ (P₁ P₂ : PolynomialAt N) (w₁ w₂ : AddMonoid.End (JH N Δ)) (m₁ m₂ : ℤ),
    m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ Evaluates Δ P₁ w₁ ∧ Evaluates Δ P₂ w₂ ∧
    w₁ * w₁ = m₁ • w₁ ∧ w₂ * w₂ = m₂ • w₂ ∧
    FrobSeparatesRel N Δ 1 w₁ ∧ FrobSeparatesRel N Δ 1 w₂ ∧
    Images.norm N Δ Δ' * w₂ = 0 ∧
    Images.complement N Δ Δ' *
      ((m₁ • (1 : AddMonoid.End (JH N Δ)) - w₁) * (m₂ • (1 : AddMonoid.End (JH N Δ)) - w₂)) = 0 ∧
    Module.finrank (PadicAlgCl 2) (LinearMap.range (extendedAction Δ 2 (PadicAlgCl 2) w₁)) ≤ 2 * k

variable {κ : CyclotomicField N ℚ →ₐ[ℚ] Qb}

/-- **Lemma 8.2(b) hypothesis from the Hecke splitting.** -/
theorem smallShared_of_heckeSplit (R : RationalCurve N Δ κ) {k : ℕ} (h : HeckeSplit N Δ Δ' k)
    (hg : 2 * k < genusFF Qb (B Δ) - 1) : SmallShared R Δ' := by
  obtain ⟨P₁, P₂, w₁, w₂, m₁, m₂, hm₁, hm₂, hw₁, hw₂, hs₁, hs₂, hsep₁, hsep₂, hW, hnon, hk⟩ := h
  obtain ⟨I, hI, -, -⟩ := exists_factors R Δ'
  let W₁ := sepCut1 I hm₁ hw₁ hs₁ hsep₁
  let W₂ := sepCut1 I hm₂ hw₂ hs₂ hsep₂
  let X := W₁.other.meet W₂.other
  let Y := W₂.other.other
  have hcov : W₁.other.op.range ≤ X.op.range ⊔ Y.op.range :=
    (W₁.other.split_le W₂.other).trans (sup_le_sup_left (W₁.other.meet_right W₂.other.other) _)
  have hY : Images.norm N Δ Δ' * Y.op = 0 := by
    have hYw : Y.op = w₂ := by
      ext x
      exact sub_sub_cancel (m₂ • x) (w₂ x)
    rw [hYw]
    exact hW
  have hQ : NoSharedBelow Δ' W₁.other := noSharedBelow_of_cover W₁.other X Y hcov hnon hY
  exact smallShared_of_size R hI W₁ hQ k hk hg

/-- `HeckeSplit` with the Frobenius separations given at the Tate level by `QuadSeparates`. -/
theorem heckeSplit_of_quad {k : ℕ} {P₁ P₂ : PolynomialAt N} {w₁ w₂ : EndJ} {m₁ m₂ : ℤ}
    (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (hw₁ : Evaluates Δ P₁ w₁) (hw₂ : Evaluates Δ P₂ w₂)
    (hs₁ : w₁ * w₁ = m₁ • w₁) (hs₂ : w₂ * w₂ = m₂ • w₂)
    {p₁ p₂ : ℕ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) {as₁ as₂ : List ℤ}
    (has₁ : ∀ a ∈ as₁, ¬ (p₁ : ℤ) ∣ a) (has₂ : ∀ a ∈ as₂, ¬ (p₂ : ℤ) ∣ a)
    (hq₁ : QuadSeparates N Δ w₁ m₁ p₁ as₁) (hq₂ : QuadSeparates N Δ w₂ m₂ p₂ as₂)
    (hW : Images.norm N Δ Δ' * w₂ = 0)
    (hnon : Images.complement N Δ Δ' * ((m₁ • (1 : EndJ) - w₁) * (m₂ • (1 : EndJ) - w₂)) = 0)
    (hk : Module.finrank (PadicAlgCl 2)
      (LinearMap.range (extendedAction Δ 2 (PadicAlgCl 2) w₁)) ≤ 2 * k) :
    HeckeSplit N Δ Δ' k :=
  ⟨P₁, P₂, w₁, w₂, m₁, m₂, hm₁, hm₂, hw₁, hw₂, hs₁, hs₂,
    frobSeparatesRel_of_quadSeparates 1 hm₁ hw₁ hs₁ hp₁ has₁ hq₁,
    frobSeparatesRel_of_quadSeparates 1 hm₂ hw₂ hs₂ hp₂ has₂ hq₂, hW, hnon, hk⟩

#print axioms commute_of_quadT
#print axioms frobSeparatesRel_of_quadSeparates
#print axioms smallShared_of_heckeSplit
#print axioms heckeSplit_of_quad

end Paper60.Lemma82
