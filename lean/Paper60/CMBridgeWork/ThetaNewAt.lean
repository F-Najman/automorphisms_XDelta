import Paper60.CMBridgeWork.ThetaMatch
import TauCeti.NumberTheory.ModularForms.Newforms.OldAtPrime

/-! # Local newness determines the level exponent of a theta series

If the prime exponent drops in the level of a matching newform, the theta
series lies in the old subspace at that prime. Its first coefficient is one,
so it cannot also lie in the Petersson-orthogonal new subspace.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped NumberField MatrixGroups ModularForm

variable {N M D p : ℕ} [NeZero N] [NeZero M] {K : Type} [Field K] [NumberField K]
    {σ : K →+* ℂ} {f : Ideal (𝓞 K)} {g : Newform N 2} {ξ : HeckeChar K σ f}
    {F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2}

/-- If the level of a match drops at `p`, every degeneracy lift in the
decomposition of the theta series is `p`-old. -/
theorem MatchesAway.mem_cuspFormsOldAt_of_factorization_lt (hg : MatchesAway g ξ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) (hM : M = D * absNorm f)
    (hF : ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff ξ n)
    (hp : p.Prime) (hlt : N.factorization p < M.factorization p) :
    F ∈ cuspFormsOldAt M 2 p := by
  have hf : f ≠ ⊥ := fun h => NeZero.ne M (by rw [hM,h,absNorm_bot,mul_zero])
  obtain ⟨hNM,hgood,-⟩ := hg.level_and_coefficients hK hd hf
  rw [← hM] at hNM hgood
  have hpN : p * N ∣ M := by
    rw [mul_comm, ← Nat.dvd_div_iff_mul_dvd hNM, hp.dvd_iff_one_le_factorization
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hNM) (NeZero.pos N)).ne',
      Nat.factorization_div hNM, Finsupp.tsub_apply]
    omega
  obtain ⟨G,he,hχ,h₁⟩ := theta_eigenform hK hd hM hF
  let A := G.toEigenformAwayFromLevel
  have ha : A.toCuspForm = F := he
  have hDM : D ∣ M := by rw [hM]; exact dvd_mul_right _ _
  have hind : g.χ.comp (ZMod.unitsMap hNM) = A.χ := hg.induces hK hd hDM hNM hχ
  have hspan := g.mem_span_levelRaise_of_comp_unitsMap_eq hNM hind A.mem_charSpace
    (fun q hq hqM => by
      let n : ℕ+ := ⟨q,hq.pos⟩
      rw [A.heckeTCuspNat_eq_eigenvalue_smul hq hqM]
      apply congrArg (· • A.toCuspForm)
      refine (A.qExpansion_coeff_eq_eigenvalue h₁ n hqM).symm.trans ?_
      rw [ha, hF n]
      exact (hgood n hqM).symm.trans (g.qExpansion_coeff_eq_eigenvalue n _))
  rw [← ha]
  refine Submodule.span_le.mpr ?_ hspan
  rintro _ ⟨d, _, hdN, rfl⟩
  exact levelRaise_mem_cuspFormsOldAt hdN hpN 2 g.toCuspForm

/-- At every prime where the theta series is new, its predicted exponent
is attained in the level of any newform matching away from finitely many primes. -/
theorem MatchesAway.not_factorization_lt_of_newAt (hg : MatchesAway g ξ)
    (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ)) (hM : M = D * absNorm f)
    (hF : ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff ξ n)
    (hp : p.Prime) (hnew : F ∈ cuspFormsNewAt M 2 p) :
    ¬ N.factorization p < M.factorization p := by
  intro hlt
  have hold := hg.mem_cuspFormsOldAt_of_factorization_lt hK hd hM hF hp hlt
  have he := Submodule.disjoint_def.mp
    (isCompl_cuspFormsOldAt_cuspFormsNewAt M 2 p).disjoint F hold hnew
  have h₁ : (qExpansion 1 F).coeff 1 = 1 := (hF ⟨1,one_pos⟩).trans (thetaCoeff_one ξ)
  simp [he, qExpansion_zero] at h₁

end Paper60.CMBridgeWork.IdealCharacters
