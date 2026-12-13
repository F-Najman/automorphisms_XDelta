import Paper60.CMBridgeWork.ExactCRT
import Paper60.CMBridgeWork.FixedConductorCount
import Paper60.CharacterHeckeWork.ConductorLocal.Result

/-! # The finite part of Lemma 6.2 as a product of local counts

The residue groups are the units of the actual rings 𝓞/f. Inverting the
finite part replaces ε/χ by χ ε without changing any conductor. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

open DimensionBridge EvenCharacterTypes
open Paper60.CharacterHeckeWork.ConductorLocal

variable {N D : ℕ}

omit [NumberField K] in
theorem exact_inv (ρ : FinPart f) : Exact ρ⁻¹ ↔ Exact ρ := by
  have e : (ρ⁻¹).ker = ρ.ker := by ext; simp [MonoidHom.mem_ker]
  rw [exact_iff_kernel,exact_iff_kernel,e]

def target (D : ℕ) (χ : (ZMod N)ˣ →* ℂˣ) : DirichletCharacter ℂ N :=
  MulChar.ofUnitHom χ * DimensionBridge.epsChar N D

theorem inverse_target [NeZero N] (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hd : D ∣ N)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    ((DimensionBridge.epsChar N D).toUnitHom / χ)⁻¹ = (target D χ).toUnitHom := by
  apply MonoidHom.ext
  intro u
  let ε := (DimensionBridge.epsChar N D).toUnitHom u
  have he : ε⁻¹ = ε := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    rw [Units.val_mul, ← pow_two]
    have hn : (↑((u : ZMod N).val : ℤ) : ZMod N) = u.val := by simp
    have e := eps_apply hD hd u _ hn
    change (ε : ℂ) = _ at e
    rw [e]
    apply TauCeti.sq_intCast_kroneckerSym_eq_one
    by_contra h
    exact ε.ne_zero (by rw [e,TauCeti.kroneckerSym_eq_zero_iff.mpr h,Int.cast_zero])
  rw [MonoidHom.inv_apply,MonoidHom.div_apply,inv_div,div_eq_mul_inv,he]
  apply Units.ext
  simp [target, ε]

/-- Pulling an integer through the two CRT decompositions commutes with the inclusion
of a single rational-prime component. -/
theorem int_single [NeZero N] (F : PF N → Ideal (𝓞 K))
    (hc : Pairwise fun i j ↦ IsCoprime (F i) (F j)) (hf : f = ⨅ i, F i)
    (h : absNorm f ∣ N) (hp : ∀ p, absNorm (F p) ∣ (p : ℕ) ^ N.factorization p)
    (p : PF N) (v : (ZMod ((p : ℕ) ^ N.factorization p))ˣ) :
    integers h (localEmb N p v) = single F hc hf p (integers (hp p) v) := by
  apply (crt F hc hf).injective
  rw [crt_single]
  funext q
  rw [crt_apply]
  have en (u : (ZMod N)ˣ) :
      reduce (hf.le.trans (iInf_le F q)) (integers h u) =
        integers (hp q) (ZMod.unitsMap (Nat.ordProj_dvd N q) u) := by
    let n : ℤ := (u : ZMod N).val
    have hn : (n : ZMod N) = u.val := by simp [n]
    apply Units.ext
    change Ideal.Quotient.factor _ (integers h u).val = _
    rw [integers_apply h u n hn,Ideal.Quotient.factor_mk,
      integers_apply (hp q) _ n (intCast_eq_unitsMap _ _ _ hn)]
  rw [en]
  have ev : ZMod.unitsMap (Nat.ordProj_dvd N q) (localEmb N p v) =
      Pi.mulSingle (M := fun j : PF N ↦ (ZMod ((j : ℕ) ^ N.factorization j))ˣ) p v q :=
    Units.ext (by rw [ZMod.unitsMap_val]; exact localEmb_cast N p v q)
  rw [ev]
  by_cases e : q = p
  · subst q; simp
  · simp [Pi.mulSingle_eq_of_ne e]

/-- The actual local conductor count, without a model for the prime ideal(s) above p. -/
abbrev LocalAllowed {m : ℕ} (h : absNorm f ∣ m) (ψ : DirichletCharacter ℂ m) :=
  {ρ : FinPart f // Exact ρ ∧ ρ.comp (integers h) = ψ.toUnitHom}

theorem int_restrict [NeZero N] (F : PF N → Ideal (𝓞 K))
    (hc : Pairwise fun i j ↦ IsCoprime (F i) (F j)) (hf : f = ⨅ i, F i)
    (h : absNorm f ∣ N) (hp : ∀ p, absNorm (F p) ∣ (p : ℕ) ^ N.factorization p)
    (ψ : DirichletCharacter ℂ N) (ρ : FinPart f) :
    ρ.comp (integers h) = ψ.toUnitHom ↔ ∀ p : PF N,
      (ρ.comp (single F hc hf p)).comp (integers (hp p)) =
        (localChar N ψ.toUnitHom p).toUnitHom := by
  have ee (p : PF N) (v : (ZMod ((p : ℕ) ^ N.factorization p))ˣ) :
      ρ (integers h (localEmb N p v)) = ψ.toUnitHom (localEmb N p v) ↔
      ρ (single F hc hf p (integers (hp p) v)) = (localChar N ψ.toUnitHom p).toUnitHom v := by
    rw [int_single F hc hf h hp, localChar_toUnitHom N ψ p.property]
  constructor
  · intro e p
    exact MonoidHom.ext fun v ↦ (ee p v).mp (DFunLike.congr_fun e _)
  · intro e
    apply (MonoidHom.cancel_right (show Function.Surjective (unitsEquivPi N).symm.toMonoidHom from (unitsEquivPi N).symm.surjective)).mp
    exact MonoidHom.functions_ext _ _ _ fun p v ↦ (ee p v).mpr (DFunLike.congr_fun (e p) v)

/-- Exact product of the true local character counts. -/
theorem residue_product [NeZero N] (F : PF N → Ideal (𝓞 K))
    (hc : Pairwise fun i j ↦ IsCoprime (F i) (F j)) (hf : f = ⨅ i, F i)
    (h : absNorm f ∣ N) (hp : ∀ p, absNorm (F p) ∣ (p : ℕ) ^ N.factorization p)
    (ψ : DirichletCharacter ℂ N) :
    Nat.card (LocalAllowed h ψ) =
      ∏ p : PF N, Nat.card (LocalAllowed (hp p) (localChar N ψ.toUnitHom p)) := by
  let E : FinPart f ≃ (∀ p : PF N, FinPart (F p)) :=
    (show FinPart f ≃ ((∀ p, (𝓞 K ⧸ F p)ˣ) →* ℂˣ) from {
        toFun := fun ρ ↦ ρ.comp (crt F hc hf).symm.toMonoidHom
        invFun := fun ρ ↦ ρ.comp (crt F hc hf).toMonoidHom
        left_inv := fun ρ ↦ MonoidHom.ext fun x ↦ by simp
        right_inv := fun ρ ↦ MonoidHom.ext fun x ↦ by simp }).trans
        (Pi.monoidHomMulEquiv (fun p ↦ (𝓞 K ⧸ F p)ˣ) ℂˣ).toEquiv
  have he (ρ : FinPart f) :
      (Exact ρ ∧ ρ.comp (integers h) = ψ.toUnitHom) ↔
      ∀ p, Exact (E ρ p) ∧ (E ρ p).comp (integers (hp p)) =
        (localChar N ψ.toUnitHom p).toUnitHom := by
    rw [exact_crt F hc hf, int_restrict F hc hf h hp, ← forall_and]
    rfl
  rw [← Nat.card_pi]
  apply Nat.card_congr
  let P (p : PF N) (ρ : FinPart (F p)) := Exact ρ ∧
    ρ.comp (integers (hp p)) = (localChar N ψ.toUnitHom p).toUnitHom
  exact (E.subtypeEquiv (q := fun ψ ↦ ∀ p, P p (ψ p)) he).trans
    (Equiv.subtypePiEquivPi (p := P))

/-- Apply the product formula after inverting the finite part. -/
theorem allowed_product [NeZero N] (F : PF N → Ideal (𝓞 K))
    (hc : Pairwise fun i j ↦ IsCoprime (F i) (F j)) (hf : f = ⨅ i, F i)
    (h : absNorm f ∣ N) (hp : ∀ p, absNorm (F p) ∣ (p : ℕ) ^ N.factorization p)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hd : D ∣ N)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    Nat.card (Allowed h D χ) =
      ∏ p : PF N, Nat.card (LocalAllowed (hp p) (localChar N (target D χ).toUnitHom p)) := by
  rw [← residue_product F hc hf h hp]
  apply Nat.card_congr
  apply (Equiv.inv (FinPart f)).subtypeEquiv
  intro ρ
  change _ ↔ Exact ρ⁻¹ ∧ (ρ⁻¹).comp (integers h) = (target D χ).toUnitHom
  rw [exact_inv,← inverse_target hD hd,← inv_inj (a := ρ.comp _)]
  rfl

end
end Paper60.CMBridgeWork.IdealCharacters
