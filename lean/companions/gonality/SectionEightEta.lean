import SectionEightTraceFinal
import Paper60.SectionSeven.ResidualEta
import Paper60.SectionSeven.ResidualPackedEta
import Paper60.SectionSeven.ResidualMatrix

/-! # Individual Section 8 traces from eta quotients with quadratic character

Use the actual intermediate subgroup. Both terms in the Hecke formula and
the adjoint on the Petersson space must account for the diamond action.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

namespace Paper60.OggPort.Scan.Eta
open Paper60.SectionEight IndependentWork.GenusEnumeration IndependentWork.HeckeInclusion
open CongruenceSubgroup UpperHalfPlane TauCeti Matrix.SpecialLinearGroup HeckeRing.GL2
open TauCeti.ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane

variable {N p m : ℕ} [NeZero N] [NeZero p]

noncomputable section

variable (H : Subgroup (ZMod N)ˣ)

abbrev Space := SH (gammaDelta N H)
abbrev hecke (p : ℕ) [NeZero p] := heckeH (gamma1_le_gammaDelta N H) (gammaDelta_le_gamma0 N H) p
abbrev diamond := diamondH (gamma1_le_gammaDelta N H) (gammaDelta_le_gamma0 N H)

def coeff (n : ℕ) : Space H →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff n).comp <|
    (TauCeti.ModularForm.qExpansionLinearMap one_pos (by
      apply Subgroup.mem_strictPeriods_iff.mpr
      apply Subgroup.map_mono (gamma1_le_gammaDelta N H)
      exact Subgroup.mem_strictPeriods_iff.mp (one_mem_strictPeriods_Gamma1_map N))
      (2 : ℤ)).comp CuspForm.toModularFormₗ

omit [NeZero N] in
theorem coeff_apply (n : ℕ) (f : Space H) :
    coeff H n f = (qExpansion 1 (f : ℍ → ℂ)).coeff n := rfl

variable {H}

theorem eq_of_coeff {bound : ℕ}
    (hbound : (gammaDelta N H).index ≤ 6 * bound) (f g : Space H)
    (h : ∀ n ≤ bound, coeff H n f = coeff H n g) : f = g := by
  apply CuspForm.toModularFormₗ_injective
  apply ModularForm.eq_of_sturm_bound
  intro i hi
  rw [Subgroup.card_quotient_mapGL_eq_index] at hi
  have hb : i ≤ bound := by omega
  have hw : (gammaDelta N H).strictWidthInfty = 1 := by
    apply Subgroup.strictWidthInfty_eq_one_of_T_mem
    apply gamma1_le_gammaDelta
    simp [ModularGroup.coe_T]
  rw [hw,
    show ⇑(CuspForm.toModularFormₗ f) = ⇑f from funext (CuspForm.toModularFormₗ_apply f),
    show ⇑(CuspForm.toModularFormₗ g) = ⇑g from funext (CuspForm.toModularFormₗ_apply g)]
  simpa only [coeff_apply] using h i hb

theorem coeff_hecke (hp : p.Prime) (hg : p.Coprime N) (f : Space H) (n : ℕ) :
    coeff H n (hecke H p f) = coeff H (p * n) f +
      if p ∣ n then (p : ℂ) * coeff H (n / p) (diamond H (ZMod.unitOfCoprime p hg) f) else 0 := by
  let h1 := gamma1_le_gammaDelta N H
  let h0 := gammaDelta_le_gamma0 N H
  change (qExpansion 1 (resH h1 (heckeH h1 h0 p f) : ℍ → ℂ)).coeff n =
    (qExpansion 1 (resH h1 f : ℍ → ℂ)).coeff (p * n) +
      if p ∣ n then (p : ℂ) * (qExpansion 1 (resH h1
        (diamondH h1 h0 (ZMod.unitOfCoprime p hg) f) : ℍ → ℂ)).coeff (n / p) else 0
  rw [resH_heckeH, resH_diamondH]
  have he := qExpansion_coeff_heckeSlashGamma1CuspFormEnd_diagCosetGamma1_of_prime 2 hp
    (resH h1 f) n
  rw [diamondOpCuspNat_of_coprime 2 hg] at he
  norm_num [heckeTCuspNat] at he ⊢
  exact he

def signedCoeff (p : ℕ) (a : ℤ) (q : ℕ → ℤ) (n : ℕ) : ℤ :=
  q (p * n) + if p ∣ n then (p : ℤ) * (a * q (n / p)) else 0

theorem hecke_eq_of_jet {bound : ℕ}
    (hbound : (gammaDelta N H).index ≤ 6 * bound)
    (hp : p.Prime) (hpN : p.Coprime N) {s : ℕ}
    (forms : Fin s → Space H) (q : Fin s → ℕ → ℤ)
    (sign : Fin s → ℤ)
    (hD : ∀ i, diamond H (ZMod.unitOfCoprime p hpN) (forms i) = (sign i : ℂ) • forms i)
    (coeffs : ∀ i n, n ≤ p * bound → coeff H n (forms i) = (q i n : ℂ))
    (A : Matrix (Fin s) (Fin s) ℤ)
    (h : ∀ i : Fin s, ∀ n : Fin (bound + 1),
      signedCoeff p (sign i) (q i) n = ∑ j : Fin s, A j i * q j n) (i : Fin s) :
    hecke H p (forms i) = ∑ j : Fin s, (A j i : ℂ) • forms j := by
  apply eq_of_coeff hbound
  intro n hn
  have hx : n ≤ p * bound := hn.trans (Nat.le_mul_of_pos_left _ hp.pos)
  have he : coeff H n (hecke H p (forms i)) = (signedCoeff p (sign i) (q i) n : ℂ) := by
    rw [coeff_hecke hp hpN, hD, map_smul, smul_eq_mul, coeffs i _ (Nat.mul_le_mul_left _ hn),
      coeffs i _ ((Nat.div_le_self _ _).trans hx)]
    by_cases hn : p ∣ n <;> simp [signedCoeff, hn]
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul, coeffs _ n hx]
  exact_mod_cast h i ⟨n, by omega⟩

omit [NeZero N] in
theorem independent_of_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (forms : ι → Space H) (degrees : Fin t → ℕ) (q : ι → Fin t → ℤ)
    (hq : ∀ i k, coeff H (degrees k) (forms i) = (q i k : ℂ))
    (W : Matrix ι (Fin t) ℤ) {c : ℤ} (hc : c ≠ 0)
    (hW : ∀ i j, (∑ k : Fin t, W i k * q j k) = if i = j then c else 0) :
    LinearIndependent ℂ forms := by
  classical
  let L (i : ι) : Space H →ₗ[ℂ] ℂ :=
    ∑ k : Fin t, (W i k : ℂ) • coeff H (degrees k)
  have hL (i j : ι) : L i (forms j) = if i = j then (c : ℂ) else 0 := by
    simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hq]
    have hw := hW i j
    by_cases h : i = j <;> simp only [h, ite_true, ite_false] at hw ⊢ <;> exact_mod_cast hw
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hz := congrArg (L i) ha
  have hs : (∑ j : ι, a j * (if i = j then (c : ℂ) else 0)) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, hL, map_zero] using hz
  rw [Finset.sum_eq_single i] at hs
  · simpa [show (c : ℂ) ≠ 0 by exact_mod_cast hc] using hs
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

omit [NeZero N] in
/-- Restrict either operator to the same basis of the invariant span. -/
private theorem restrict_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    (forms : ι → Space H) (hli : LinearIndependent ℂ forms)
    (L : Module.End ℂ (Space H)) (A : Matrix ι ι ℤ)
    (hA : ∀ i, L (forms i) = ∑ j : ι, (A j i : ℂ) • forms j) :
    let W := Submodule.span ℂ (Set.range forms)
    let b := Module.Basis.span hli
    ∃ h : ∀ w ∈ W, L w ∈ W, L.restrict h =
      Matrix.toLin b b (fun i j ↦ (A i j : ℂ)) := by
  let W := Submodule.span ℂ (Set.range forms)
  let b : Module.Basis ι ℂ W := Module.Basis.span hli
  have hstable : ∀ w ∈ W, L w ∈ W := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [show L (forms i) = _ from hA i]
        exact Submodule.sum_mem _ (fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range_self j)))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  let C : Matrix ι ι ℂ := fun i j ↦ (A i j : ℂ)
  have hmat : L.restrict hstable = C.toLin b b := by
    apply b.ext
    intro i
    apply Subtype.ext
    rw [Matrix.toLin_self]
    have hb (j : ι) : (b j : Space H) = forms j := Module.Basis.coe_span_apply hli j
    rw [LinearMap.coe_restrict_apply, hb]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb, C]
    exact hA i
  exact ⟨hstable, hmat⟩

def adjointMatrix {ι : Type} (sign : ι → ℤ) (A : Matrix ι ι ℤ) : Matrix ι ι ℤ :=
  fun i j ↦ sign i * A i j

/-- On the stable span, the matrix of the adjoint is obtained by signing
the *rows* of the Hecke matrix, including in the presence of mixed characters. -/
theorem trace_bound {ι : Type} [Fintype ι] [DecidableEq ι] (hg : p.Coprime N)
    (forms : ι → Space H) (hli : LinearIndependent ℂ forms)
    (sign : ι → ℤ) (A : Matrix ι ι ℤ)
    (hA : ∀ i, hecke H p (forms i) = ∑ j : ι, (A j i : ℂ) • forms j)
    (hD : ∀ i, diamond H (ZMod.unitOfCoprime p hg)⁻¹ (forms i) = (sign i : ℂ) • forms i) :
    ((adjointMatrix sign A * A).trace : ℝ) ≤
      (LinearMap.trace ℂ (Space H) (sumSqOp (gamma1_le_gammaDelta N H)
        (gammaDelta_le_gamma0 N H) p hg)).re := by
  let h1 := gamma1_le_gammaDelta N H
  let h0 := gammaDelta_le_gamma0 N H
  have : (gammaDelta N H).FiniteIndex := Subgroup.finiteIndex_of_le h1
  have : FiniteDimensional ℂ (Space H) := finiteDimensional_SH
  let T := hecke H p
  let U := diamond H (ZMod.unitOfCoprime p hg)⁻¹ * T
  let B := adjointMatrix sign A
  let W := Submodule.span ℂ (Set.range forms)
  have hB (i : ι) : U (forms i) = ∑ j : ι, (B j i : ℂ) • forms j := by
    simp only [U, T, mul_apply_eq_comp, hA, map_sum, map_smul, hD, smul_smul, B,
      adjointMatrix, Int.cast_mul, mul_comm]
  obtain ⟨hs, hT⟩ := restrict_eq forms hli T A hA
  obtain ⟨hu, hU⟩ := restrict_eq forms hli U B hB
  have hsq : (U * T).restrict (fun w hw ↦ hu _ (hs w hw)) =
      (U.restrict hu) * (T.restrict hs) := by
    ext x
    rfl
  have htrace := (trace_restrict_le (peterssonCoreH h1) T U
    (peterssonCoreH_adj h1 h0 hg) W hs hu).1
  rw [hsq, hU, hT, Module.End.mul_eq_comp, ← Matrix.toLin_mul, Matrix.trace_toLin_eq] at htrace
  let X : Matrix ι ι ℂ := fun i j ↦ (B i j : ℂ)
  let Y : Matrix ι ι ℂ := fun i j ↦ (A i j : ℂ)
  have hcast : (X * Y).trace = (((B * A).trace : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, X, Y]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re] at htrace
  exact htrace

structure Data (N m : ℕ) (r : ℕ → ℤ) (order : ℕ) : Prop where
  weight : (∑ d ∈ N.divisors, r d) = 2 * 2
  first : (∑ d ∈ N.divisors, (d : ℤ) * r d) = 24 * (order : ℤ)
  second : (24 : ℤ) ∣ ∑ d ∈ N.divisors, ((N / d : ℕ) : ℤ) * r d
  positive : ∀ d ∈ N.divisors, 0 < etaQuotientOrder N r d
  character : ∀ d : Fin N, Nat.Coprime d N → m.testBit d.val = true →
    (∏ δ ∈ N.divisors, kroneckerSym (δ : ℤ) (d.val : ℤ) ^ (r δ % 2).toNat) = 1

private theorem cast_kronecker_zpow {d b : ℤ} (h : d.gcd b = 1) (r : ℤ) :
    (kroneckerSym d b : ℂ) ^ r = ((kroneckerSym d b ^ (r % 2).toNat : ℤ) : ℂ) := by
  have hs : (kroneckerSym d b : ℂ) ^ (2 : ℕ) = 1 := sq_intCast_kroneckerSym_eq_one h
  have hn : (kroneckerSym d b : ℂ) ≠ 0 := by
    intro hz
    simp [hz] at hs
  calc
    _ = (kroneckerSym d b : ℂ) ^ (r % 2 + 2 * (r / 2)) := by congr 1; omega
    _ = _ := by
      rw [zpow_add₀ hn, zpow_mul, zpow_ofNat, hs, one_zpow, mul_one, Int.cast_pow,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

omit [NeZero N] in
private theorem eta_first {r : ℕ → ℤ} {order : ℕ} (h : Data N m r order) :
    (24 : ℤ) ∣ ∑ d ∈ N.divisors, (d : ℤ) * r d := ⟨order, h.first⟩

def charValue (N : ℕ) (r : ℕ → ℤ) (b : ℕ) : ℤ :=
  ∏ δ ∈ N.divisors, kroneckerSym (δ : ℤ) (b : ℤ) ^ (r δ % 2).toNat

variable {r : ℕ → ℤ} {order : ℕ}

private theorem char_eval (h : Data N m r order) (u : (ZMod N)ˣ) :
    ((etaQuotientChar N r 2 h.weight (eta_first h) h.second u : ℂˣ) : ℂ) =
      (charValue N r (u : ZMod N).val : ℂ) := by
  let d : Fin N := ⟨(u : ZMod N).val, ZMod.val_lt _⟩
  have hcop : Nat.Coprime d N := ZMod.val_coe_unit_coprime u
  have hcast : ((d.val : ℤ) : ZMod N) = (u : ZMod N) := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val _
  rw [etaQuotientChar_apply h.weight (eta_first h) h.second u hcast]
  rw [zpow_ofNat, sq_intCast_kroneckerSym_eq_one (by simp), one_mul]
  simp only [charValue, Int.cast_prod]
  refine Finset.prod_congr rfl fun δ hδ ↦ ?_
  have hg : (δ : ℤ).gcd (d.val : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hδ) hcop.symm
  simpa only [Int.cast_pow] using cast_kronecker_zpow hg (r δ)

def form (hv : validB N m = true) (h : Data N m r order) : Space (maskSub m hv) :=
  etaQuotientCuspFormGammaDelta N (maskSub m hv) r 2 h.weight
    (eta_first h) h.second h.positive (by
      intro u hu
      apply MonoidHom.mem_ker.mpr
      apply Units.ext
      rw [char_eval h, Units.val_one]
      exact_mod_cast h.character ⟨_, ZMod.val_lt _⟩ (ZMod.val_coe_unit_coprime u)
        (mem_maskSub.mp hu))

theorem coeff_form (hv : validB N m = true) (h : Data N m r order) (n : ℕ) :
    coeff _ n (form hv h) = ((PowerSeries.coeff n (etaEulerSeries N r order) : ℤ) : ℂ) := by
  rw [coeff_apply, show ⇑(form hv h) = (fun τ : ℍ ↦ etaQuotient N r τ) from rfl,
    qExpansion_etaQuotient_eq_etaEulerSeries N _ _ h.first, PowerSeries.coeff_map]
  rfl

theorem diamond_form (hv : validB N m = true) (h : Data N m r order) (u : (ZMod N)ˣ) :
    diamond _ u (form hv h) = (charValue N r (u : ZMod N).val : ℂ) • form hv h := by
  obtain ⟨g, rfl⟩ := Gamma0Map_toHomUnits_surjective u
  apply resH_injective (gamma1_le_gammaDelta N (maskSub m hv))
  unfold diamond
  rw [resH_diamondH]
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp 2 _ g rfl, ← char_eval h]
  exact TauCeti.slash_mapGL_eq_smul_of_mem_functionCharSpace
    (etaQuotient_mem_functionCharSpace h.weight (eta_first h) h.second) g

/-- The arithmetic checks suffice for a lower bound on the actual full trace.
The pivot minor only proves independence. Stability uses the whole Sturm range. -/
theorem certificate {s bound : ℕ} (p : ℕ) [Fact p.Prime] (hg : ¬ p ∣ N)
    (hv : validB N m = true)
    (hbound : psiB N * (N.totient / sizeB N m) ≤ 6 * bound)
    {exponents : Fin s → ℕ → ℤ} {orders : Fin s → ℕ}
    (data : ∀ i, Data N m (exponents i) (orders i))
    (q : Fin s → ℕ → ℤ)
    (hq : ∀ i n, n ≤ p * bound → coeff _ n (form hv (data i)) = (q i n : ℂ))
    (sign : Fin s → ℤ)
    (hs : let u := ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hg)
          ∀ i, charValue N (exponents i) (u : ZMod N).val = sign i ∧
            charValue N (exponents i) (↑u⁻¹ : ZMod N).val = sign i)
    (degrees : Fin s → ℕ) (hdeg : ∀ i, degrees i ≤ p * bound)
    (W : Matrix (Fin s) (Fin s) ℤ) {c : ℤ} (hc : c ≠ 0)
    (hW : ∀ i j, (∑ k, W i k * q j (degrees k)) = if i = j then c else 0)
    (A : Matrix (Fin s) (Fin s) ℤ)
    (hA : ∀ i, ∀ n : Fin (bound + 1),
      signedCoeff p (sign i) (q i) n = ∑ j, A j i * q j n)
    (t : ℤ) (ht : (adjointMatrix sign A * A).trace = t) :
    (t : ℝ) ≤ fullTrace (maskSub m hv) p hg := by
  let H := maskSub m hv
  have hp : p.Prime := Fact.out
  have hcop := hp.coprime_iff_not_dvd.mpr hg
  let u := ZMod.unitOfCoprime p hcop
  let F (i : Fin s) := form hv (data i)
  have hi : LinearIndependent ℂ F := independent_of_coeff F degrees
    (fun i j ↦ q i (degrees j)) (fun i k ↦ hq i _ (hdeg k)) W hc hW
  have hb : (gammaDelta N H).index ≤ 6 * bound := by
    rw [index_gammaDelta, index_Gamma0_eq_psiB, index_maskSub]
    exact hbound
  have hd (i : Fin s) : diamond H u (F i) = (sign i : ℂ) • F i := by
    rw [← (hs i).1]
    exact diamond_form hv (data i) u
  have hd' (i : Fin s) : diamond H u⁻¹ (F i) = (sign i : ℂ) • F i := by
    rw [← (hs i).2]
    exact diamond_form hv (data i) u⁻¹
  rw [← ht, trace_comparison]
  exact trace_bound hcop F hi sign A (hecke_eq_of_jet hb hp hcop F q sign hd hq A hA) hd'

end
end Paper60.OggPort.Scan.Eta
