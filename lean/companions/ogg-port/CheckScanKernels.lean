import CheckRibetComplete
import Paper60.CharacterHeckeWork.CMInertKernel.Result

/-! # The inert-prime scan in Section 7

For every negative fundamental discriminant dividing the level, take the
joint kernel of the inert good primes up to 60 in the actual character space.
The sum contains every CM oldform, including those from proper lower levels.
-/

set_option autoImplicit false
set_option quotPrecheck false
namespace Paper60.OggPort.Scan
open CMBridgeWork.DimensionBridge CMBridgeWork.IdealCharacters
open CharacterHeckeWork.CMInertKernel
open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti HeckeRing.GL2
noncomputable section

/-- Good primes at most 60 inert in the field of discriminant `-D`. -/
def inertPrimes (N D : ℕ) : Finset {q : ℕ // q.Prime ∧ Nat.Coprime q N} :=
  ((Finset.range 61).subtype fun q => q.Prime ∧ Nat.Coprime q N).filter
    (fun q => kroneckerSym (-(D : ℤ)) q.val = -1)

theorem mem_inertPrimes {N D : ℕ} {q : {q : ℕ // q.Prime ∧ Nat.Coprime q N}} :
    q ∈ inertPrimes N D ↔ q.val ≤ 60 ∧ kroneckerSym (-(D : ℤ)) q.val = -1 := by
  rw [inertPrimes, Finset.mem_filter, Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff]

variable (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
local notation "S" => CuspForm ((Gamma1 N).map (mapGL ℝ)) 2
local notation "I" => (ZMod N)ˣ ⊕ {q : ℕ // q.Prime ∧ Nat.Coprime q N}

/-- The contribution to the scan from the field of discriminant `-D`. -/
def scanBlock (D : ℕ) : Submodule ℂ S :=
  actualSpace N χ ⊓ ⨅ q ∈ inertPrimes N D, LinearMap.ker (lrEndFamily N 2 (.inr q))

/-- The scan space `Wχ` is the sum of the joint kernels over all eligible fields. -/
def scanSpace : Submodule ℂ S := ⨆ D ∈ discSet N, scanBlock N χ D

theorem cmSubspaceBy_le_scanBlock (D : ℕ) : cmSubspaceBy N χ D ≤ scanBlock N χ D :=
  cmSubspaceBy_le_actualSpace_inf_iInf_ker N χ D (inertPrimes N D)
    (fun _ h => (mem_inertPrimes.mp h).2)

theorem scanSpace_le_actualSpace : scanSpace N χ ≤ actualSpace N χ :=
  iSup₂_le fun _ _ => inf_le_left

/-- The primitive level is the absolute discriminant times the conductor
norm, so the discriminant still divides the level of each degeneracy image. -/
theorem cmSubspace_le_scanSpace : cmSubspace N χ ≤ scanSpace N χ := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, ⟨hind, D, hd, hcm⟩, rfl⟩
  obtain ⟨K, _, _, σ, hK, hD⟩ := quadratic_field hd
  obtain ⟨ξ, ⟨hlev, _⟩, _⟩ := (Ribet.heckeRibet σ hK hD).classify x.1.val.1 x.2 hcm
  have hdvd : D ∣ N := (show D ∣ (x.1.val.1 : ℕ) from ⟨_, hlev⟩).trans
    (dvd_of_mul_left_dvd x.1.property)
  have hmem := mem_discSet.mpr ⟨⟨hdvd, NeZero.ne N⟩, hd⟩
  apply Submodule.mem_iSup_of_mem D
  apply Submodule.mem_iSup_of_mem hmem
  apply cmSubspaceBy_le_scanBlock
  exact Submodule.subset_span ⟨x, ⟨hind, hcm⟩, rfl⟩

theorem finrank_cmSubspace_le_scanSpace :
    Module.finrank ℂ (cmSubspace N χ) ≤ Module.finrank ℂ (scanSpace N χ) :=
  Submodule.finrank_mono (cmSubspace_le_scanSpace N χ)

/-- All the operators involved in the scan are diagonal on the common
spanning family of degeneracy images of primitive forms. -/
theorem lrEndFamily_commute (s t : I) :
    Commute (lrEndFamily N 2 s) (lrEndFamily N 2 t) := by
  refine LinearMap.ext_on (Newform.span_levelRaise_eq_top N 2) ?_
  rintro _ ⟨M, d, hM, hd, h, g, rfl⟩
  let m : ℕ+ := ⟨M, Nat.pos_of_ne_zero hM.out⟩
  let v : Σ M : {M : ℕ+ // (M : ℕ) ∣ N}, Newform M.val 2 :=
    ⟨⟨m, dvd_of_mul_left_dvd h⟩, g⟩
  let u : {d : ℕ+ // (d : ℕ) * v.1.val ∣ N} := ⟨⟨d, Nat.pos_of_ne_zero hd.out⟩, h⟩
  let f := lrFiber N 2 v u
  have he (i : I) : lrEndFamily N 2 i f = lrEigenvalues N 2 v i • f :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp
      (span_range_lrFiber_le 2 v (Submodule.subset_span (Set.mem_range_self u))) i)
  change lrEndFamily N 2 s (lrEndFamily N 2 t f) = lrEndFamily N 2 t (lrEndFamily N 2 s f)
  rw [he t, he s, map_smul, map_smul, he s, he t, smul_comm]

theorem actualSpace_stable (t : I) :
    ∀ ⦃f⦄, f ∈ actualSpace N χ → lrEndFamily N 2 t f ∈ actualSpace N χ := by
  intro f hf
  rcases t with u | q
  · rw [show lrEndFamily N 2 (.inl u) f = (χ u : ℂ) • f from
      (mem_cuspFormCharSpace_iff 2 χ f).mp hf u]
    exact (actualSpace N χ).smul_mem _ hf
  · exact heckeTCuspNat_mem_cuspFormCharSpace 2 χ q.property.1 hf

theorem scanBlock_stable (D : ℕ) (t : I) :
    ∀ ⦃f⦄, f ∈ scanBlock N χ D → lrEndFamily N 2 t f ∈ scanBlock N χ D := by
  rintro f ⟨hf, hk⟩
  refine ⟨actualSpace_stable N χ t hf, ?_⟩
  refine (Submodule.mem_iInf _).mpr fun q => (Submodule.mem_iInf _).mpr fun hq => ?_
  have hzero := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hk q) hq)
  apply LinearMap.mem_ker.mpr
  have he := LinearMap.congr_fun (lrEndFamily_commute N (.inr q) t).eq f
  simp only [mul_apply_eq_comp] at he
  rw [he, hzero, map_zero]

/-- Every diamond and every good prime Hecke operator preserves the scan space. -/
theorem scanSpace_stable (t : I) :
    ∀ ⦃f⦄, f ∈ scanSpace N χ → lrEndFamily N 2 t f ∈ scanSpace N χ := by
  change scanSpace N χ ≤ (scanSpace N χ).comap (lrEndFamily N 2 t)
  refine iSup₂_le fun D hD f hf => ?_
  apply Submodule.mem_comap.mpr
  apply Submodule.mem_iSup_of_mem D
  apply Submodule.mem_iSup_of_mem hD
  exact scanBlock_stable N χ D t hf

#print axioms mem_inertPrimes
#print axioms cmSubspaceBy_le_scanBlock
#print axioms cmSubspace_le_scanSpace
#print axioms scanSpace_le_actualSpace
#print axioms finrank_cmSubspace_le_scanSpace
#print axioms lrEndFamily_commute
#print axioms actualSpace_stable
#print axioms scanBlock_stable
#print axioms scanSpace_stable

end
end Paper60.OggPort.Scan
