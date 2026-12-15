import CheckRibetWeights
import TauCeti.Analysis.Normed.Ring.Ultra

/-! # Auxiliary split primes with prescribed trace precision
Chebotarev in a neighbourhood of the identity gives a large split prime
where the coefficient is arbitrarily close to two in a *fixed* adic norm.
In particular that coefficient is nonzero. This does not yet give a unit
at the varying prime itself. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.RibetRestriction CMBridgeWork.IdealCharacters
open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti.Multiquadratic ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

noncomputable section
local notation "ℚbar" => AlgebraicClosure ℚ
open NumberField Ideal CMThetaForms TauCeti
open scoped NumberField Classical Topology

namespace Ribet
variable {N D : ℕ} [NeZero N]
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

variable {ι : ℂ ≃+* PadicAlgCl p} {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ}
    {g : Newform N 2}

local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

/-- The chosen Frobenius may be taken in any prescribed neighbourhood
of one in the quadratic subgroup. -/
theorem exists_split_near_one (S : Finset ℕ) {W : Set U} (hW : W ∈ 𝓝 (1 : U)) :
    ∃ (ℓ : ℕ) (A : ValuationSubring ℚbar) (τ : Gal) (h : τ ∈ U),
      ℓ.Prime ∧ ℓ ∉ S ∧ A.LiesOverPrime ℓ ∧ A.IsFrobeniusAt τ ℓ ∧ (⟨τ,h⟩ : U) ∈ W := by
  have hU : (U : Set Gal) ∈ 𝓝 (1 : Gal) :=
    (cmSign_continuous hd κ).continuousAt.preimage_mem_nhds
      (isOpen_discrete ({1} : Set ℤˣ) |>.mem_nhds (by simp))
  change W ∈ 𝓝 (⟨1,(U).one_mem⟩ : U) at hW
  rw [nhds_subtype_eq_comap,Filter.mem_comap] at hW
  obtain ⟨T,hT,hTW⟩ := hW
  obtain ⟨E,hE,hEU⟩ := (krullTopology_mem_nhds_one_iff ℚ ℚbar _).mp
    (Filter.inter_mem hU hT)
  let : FiniteDimensional ℚ E := hE
  obtain ⟨F,hF,hNF,hGal,hAlg,hST,hker⟩ :=
    E.fixingSubgroup_isOpen.exists_numberField_ker_restrictNormalHom_le
  let := hF
  let := hNF
  let := hGal
  let := hAlg
  let := hST
  let H := (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℚbar) F).ker
  obtain ⟨ℓ,A,τ,r,hℓ,hS,hA,hτ,hr⟩ :=
    FrobeniusDensity.exists_isFrobeniusAt_conj_mem_of_le_ker F (le_refl H) S 1
  rw [inv_one,mul_one] at hr
  have ht : τ ∈ H := by
    simpa [mul_assoc] using (inferInstance : H.Normal).mem_comm hr
  obtain ⟨hu,hw⟩ := hEU (hker ht)
  exact ⟨ℓ,A,τ,hu,hℓ,hS,hA,hτ,hTW (show (⟨τ,hu⟩ : U) ∈ _ from hw)⟩

theorem exists_split_trace_near_two (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ B < ℓ ∧ ℓ.Coprime (N * D) ∧ ℓ ≠ p ∧
      kroneckerSym (-(D : ℤ)) ℓ = 1 ∧ qCoeff g.toCuspForm ℓ ≠ 0 ∧
        ‖ι (qCoeff g.toCuspForm ℓ) - 2‖ < ε := by
  let S := insert p (Finset.range (B+1) ∪ (N*D).primeFactors)
  let tr := fun s : U => (ψ s : k) + (ψ (conjugate hd κ s) : k)
  have hc : Continuous (conjugate hd κ) :=
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _
  have ht : Continuous tr :=
    (Units.continuous_val.comp hg.continuous).add (Units.continuous_val.comp (hg.continuous.comp hc))
  have he : tr 1 = 2 := by
    have e : conjugate hd κ 1 = 1 := by ext; simp [conjugate]
    simp [tr,e,one_add_one_eq_two]
  have hw : {s | tr s ≠ 0 ∧ ‖tr s - 2‖ < ε} ∈ 𝓝 (1 : U) :=
    Filter.inter_mem (ht.continuousAt.eventually_ne (by rw [he]; norm_num))
      ((ht.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds (by simpa [he])))
  obtain ⟨ℓ,A,τ,hu,hℓ,hS,hA,hτ,h⟩ := exists_split_near_one hd κ S hw
  simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_range,not_or] at hS
  have hd0 : D ≠ 0 := by simpa using NeZero.ne (-(D:ℤ)).natAbs
  have hc' : ℓ.Coprime (N * D) := hℓ.coprime_iff_not_dvd.mpr fun h =>
    hS.2.2 (Nat.mem_primeFactors.mpr ⟨hℓ,h,mul_ne_zero (NeZero.ne N) hd0⟩)
  obtain ⟨hn,hd'⟩ := Nat.coprime_mul_iff_right.mp hc'
  have hk := cmSign_frobenius hd κ hℓ (by simpa using hℓ.coprime_iff_not_dvd.mp hd') A hA τ hτ
  rw [MonoidHom.mem_ker.mp hu] at hk
  have hr : ι (qCoeff g.toCuspForm ℓ) = tr ⟨τ,hu⟩ :=
    (hg.split ℓ hℓ (hℓ.coprime_iff_not_dvd.mp hn) hS.1 A hA τ hτ hu _
      (other_outside hd κ) (conjugate hd κ ⟨τ,hu⟩).property).1
  exact ⟨ℓ,hℓ,by omega,hc',hS.1,hk.symm,
    fun hz => h.1 (by rw [← hr,hz,map_zero]),by rw [hr]; exact h.2⟩

include hd κ in
/-- For every CM newform there are arbitrarily large split primes whose
trace is nonzero and is a nonunit in a fixed 2-adic embedding. In fact
at that embedding it has the same norm as 2. -/
theorem exists_split_trace_two_adic (hg : HasCMBy g D) (B : ℕ) :
    ∃ (ι : ℂ ≃+* PadicAlgCl 2) (ℓ : ℕ), ℓ.Prime ∧ B < ℓ ∧ ℓ.Coprime (N * D) ∧ ℓ ≠ 2 ∧
      kroneckerSym (-(D : ℤ)) ℓ = 1 ∧ qCoeff g.toCuspForm ℓ ≠ 0 ∧
        ‖ι (qCoeff g.toCuspForm ℓ)‖ = ‖(2 : PadicAlgCl 2)‖ ∧
        ∀ n : ℕ, 0 < n → (qCoeff g.toCuspForm ℓ) ^ n ≠ (ℓ : ℂ) ^ n := by
  obtain ⟨ι,ψ,hψ⟩ := exists_cmFrobenius_equiv hd κ g 2 hg
  have hp : 0 < ‖(2 : PadicAlgCl 2)‖ := norm_pos_iff.mpr (by norm_num)
  obtain ⟨ℓ,hℓ,hB,hc,hne,hs,hq,hclose⟩ := exists_split_trace_near_two hd κ hψ B hp
  have he : ‖ι (qCoeff g.toCuspForm ℓ)‖ = ‖(2 : PadicAlgCl 2)‖ :=
    (IsUltrametricDist.norm_eq_of_norm_sub_lt_left ((norm_sub_rev _ _).trans_lt hclose)).symm
  refine ⟨ι,ℓ,hℓ,hB,hc,hne,hs,hq,he,?_⟩
  have hlt : ‖(2 : PadicAlgCl 2)‖ < 1 := by
    have h : ‖((2 : ℕ) : PadicAlgCl 2)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[2] (PadicAlgCl 2)), norm_algebraMap']
      exact Padic.norm_p_lt_one
    simpa using h
  have hunit : ‖(ℓ : PadicAlgCl 2)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[2] (PadicAlgCl 2)), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr <| Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h).symm
  intro n hn hbad
  have e := congrArg (fun z => ‖ι z‖) hbad
  simp only [map_pow, norm_pow, he, map_natCast, hunit, one_pow] at e
  exact (pow_lt_one₀ (norm_nonneg _) hlt hn.ne').ne e

#print axioms exists_split_trace_two_adic
#print axioms exists_split_near_one
#print axioms exists_split_trace_near_two

end Ribet
end
end Paper60.OggPort
