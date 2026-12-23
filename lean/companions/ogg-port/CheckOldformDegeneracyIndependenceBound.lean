import CheckIntermediateTateInvariants
import Theorems.Thm_ModularCurve_exists_monic_aeval_tateGenOpH_T_eq_zero_forall_norm_root_lt
import Theorems.Thm_ModularCurve_exists_pos_tateGenOpH_dia_pow_eq_one
import Theorems.Thm_DualAssembly_sq_ne_natCast_sq_mul_of_joint_eigenvector_of_pow_eq_one_of_aeval_eq_zero_noFree
import Theorems.Thm_ModularCurve_diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar

set_option autoImplicit false

namespace Paper60.OggPort

open ModularCurve AlgebraicCurve Paper60.OggHecke.PeriodTate Paper60.OggJacobianAudit
open scoped TensorProduct

noncomputable section

variable (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (p : ℕ) [Fact p.Prime]

open P2MW.S_ModularCurve_exists_monic_aeval_tateGenOpH_T_eq_zero_forall_norm_root_lt.SpecTpRed in
/-- The strict complex root bound for a good Hecke generator uses the same
integral period polynomial at every Tate prime. -/
theorem exists_monic_aeval_arithmeticHecke_eq_zero_forall_norm_root_lt
    (q : Nat.Primes) (hqN : ¬ (q : ℕ) ∣ N) :
    ∃ P : Polynomial ℤ, P.Monic ∧
      Polynomial.aeval (tateGenOpH N H ∅ p (.T q q.prop (Set.notMem_empty _) hqN)) P = 0 ∧
      ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ < ((q : ℕ) + 1 : ℕ) := by
  classical
  obtain ⟨n, b, hli, -⟩ :=
    exists_basis_periodLatticeOf_linearIndependent_real_span_eq_top_of_isCongruenceSubgroup
      (CohCarrier.GammaH N H) (isCongruenceSubgroup_gammaH N H)
  have : Module.Free ℤ ↥(Lat N H) := Module.Free.of_basis b
  have : Module.Finite ℤ ↥(Lat N H) := Module.Finite.of_basis b
  refine ⟨(TΛ N H q.prop hqN).charpoly, LinearMap.charpoly_monic _,
    aeval_tateGenOpH_charpoly N H p q.prop hqN ∅ (Set.notMem_empty _) (heckeDiamondInputsHAll N H),
    fun z hz => ?_⟩
  obtain ⟨μ, hμz, φ, hφ0, hφ⟩ :=
    exists_eigen_of_aeval_charpoly_restrict_eq_zero (Lat N H) b
      (TV N H q.prop hqN) (TV_mem N H q.prop hqN) hli z hz
  have := finiteDimensional_gammaH N H 2
  obtain ⟨f, hf0, hf⟩ := exists_eigenvector_of_dualMap (CuspForm.heckeTLinH 2 q.prop hqN) μ φ hφ0 hφ
  have hbd := norm_sq_lt_of_heckeTLinH_eq_smul N H 2 q.prop hqN f hf0 μ hf
  have hnorm : ‖z‖ = ‖μ‖ := by
    rcases hμz with rfl | rfl
    · rfl
    · exact (Complex.norm_conj z).symm
  rw [hnorm, Nat.cast_add, Nat.cast_one]
  rw [sub_self, zpow_zero, mul_one] at hbd
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hbd

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra ℤ_[p] k]

local notation "V" => k ⊗[ℤ_[p]] TateModule p (JH N H)

set_option linter.style.haveILetI false in
/-- A joint good-prime Hecke and diamond eigenvalue pair has nonzero prime-step
degeneracy Gram determinant over any algebraically closed Tate coefficient field. -/
theorem intermediateHecke_eigenvalue_sq_ne_prime_add_one_sq_mul
    (q : Nat.Primes) (hqN : ¬ (q : ℕ) ∣ N) (d : (ZMod N)ˣ) (v : V) (a e : k) (hv : v ≠ 0)
    (hT : intermediateHeckeTate N H p k q v = a • v)
    (hD : intermediateDiamondTate N H p k d v = e • v) :
    a ^ 2 ≠ (((q : ℕ) + 1 : ℕ) : k) ^ 2 * e := by
  obtain ⟨P, hm, hP, hroots⟩ := exists_monic_aeval_arithmeticHecke_eq_zero_forall_norm_root_lt N H p q hqN
  obtain ⟨m, hm0, hmD⟩ := exists_pos_tateGenOpH_dia_pow_eq_one N p H ∅ d
  have hT' : (tateGenOpH N H ∅ p (.T q q.prop (Set.notMem_empty _) hqN)).baseChange k v = a • v := by
    letI : NeZero (q : ℕ) := ⟨q.prop.ne_zero⟩
    have hop : genOpH N H ∅ (.T q q.prop (Set.notMem_empty _) hqN) =
        heckeOperatorHAlong (AlgebraicClosure ℚ) N H q := genOpH_T N H ∅ q q.prop (Set.notMem_empty _) hqN
    have hmap : tateGenOpH N H ∅ p (.T q q.prop (Set.notMem_empty _) hqN) =
        tateMap p (heckeOperatorHAlong (AlgebraicClosure ℚ) N H q) := by
      refine LinearMap.ext fun x => Subtype.ext (funext fun j => ?_)
      rw [tateGenOpH_apply_coe, coe_tateMap_apply, hop]
    rw [hmap]
    exact hT
  have hD' : (tateGenOpH N H ∅ p (.dia d)).baseChange k v = e • v := by
    have hmap : tateGenOpH N H ∅ p (.dia d) = tateMap p (diamondHBar N H d) := by
      refine LinearMap.ext fun x => Subtype.ext (funext fun j => ?_)
      rw [tateGenOpH_apply_coe, coe_tateMap_apply, genOpH_dia]
    rw [hmap]
    exact hD
  have he := DualAssembly.sq_ne_natCast_sq_mul_of_joint_eigenvector_of_pow_eq_one_of_aeval_eq_zero_noFree
    p k _ _ m hm0 hmD ((q : ℕ) + 1) P hm hP hroots v a e hv hT' hD'
  simpa only [map_natCast] using he

local notation "V₁" => k ⊗[ℤ_[p]] TateModule p (JOne N)

omit [CharZero k] [IsAlgClosed k] in
private theorem mem_diamondFixedTateSubmodule_bot (x : V₁) :
    x ∈ diamondFixedTateSubmodule N ⊥ p k := by
  refine (mem_diamondFixedTateSubmodule N ⊥ p k x).mpr fun d => ?_
  have hd : d.val = 1 := Subgroup.mem_bot.mp d.property
  have hd₁ : (diamondRepresentative N d : ZMod N) = (1 : ℕ) := by
    rw [show (diamondRepresentative N d : ZMod N) = (d.val : ZMod N) from ZMod.natCast_zmod_val _, hd]
    simp
  have he : diamondOneBar N (diamondRepresentative N d) = diamondOneBar N 1 :=
    diamondOneBar_eq_of_natCast_eq N (ZMod.val_coe_unit_coprime d.val) (Nat.coprime_one_left N) hd₁
  have hOne := (diamondAut_congr_and_mul_and_one_and_inv_and_diamondAutBar N).2.2.2.2.2.2.1
  have hh : diamondOneBar N 1 = LinearMap.id := by
    apply LinearMap.ext
    intro y
    rw [diamondOneBar_apply, hOne]
    change (SemilinearAut.ofAlgAut 1) • y = y
    rw [map_one, one_smul]
  unfold oneDiamondTate
  rw [he, hh]
  change (tateMap p (AddMonoidHom.id (JOne N))).baseChange k x = x
  rw [show tateMap p (AddMonoidHom.id (JOne N)) = LinearMap.id from
    LinearMap.ext fun _ => Subtype.ext (funext fun _ => rfl), LinearMap.baseChange_id, LinearMap.id_apply]

/-- The same nonvanishing applies to the actual `J₁(N)` Tate eigenspaces. -/
theorem oneHecke_eigenvalue_sq_ne_prime_add_one_sq_mul
    (q : Nat.Primes) (hqN : ¬ (q : ℕ) ∣ N) (v : V₁) (a e : k) (hv : v ≠ 0)
    (hT : oneHeckeTate N p k q v = a • v)
    (hD : oneDiamondTate N p k q v = e • v) :
    a ^ 2 ≠ (((q : ℕ) + 1 : ℕ) : k) ^ 2 * e := by
  obtain ⟨E, _, _, hET, hED⟩ := exists_intermediateTateEquiv_diamondFixed_operators N ⊥ p k
  let w := E.symm ⟨v, mem_diamondFixedTateSubmodule_bot N p k v⟩
  have hw : (E w : V₁) = v := congrArg Subtype.val (E.apply_symm_apply _)
  have hw₀ : w ≠ 0 := by
    intro h
    rw [h, map_zero, Submodule.coe_zero] at hw
    exact hv hw.symm
  let d := ZMod.unitOfCoprime q ((q.prop.coprime_iff_not_dvd).mpr hqN)
  refine intermediateHecke_eigenvalue_sq_ne_prime_add_one_sq_mul N ⊥ p k q hqN d w a e hw₀ ?_ ?_
  · apply E.injective
    apply Subtype.ext
    rw [← hET q hqN, map_smul, Submodule.coe_smul, hw, hT]
  · apply E.injective
    apply Subtype.ext
    rw [← hED q ((q.prop.coprime_iff_not_dvd).mpr hqN), map_smul, Submodule.coe_smul, hw, hD]

#print axioms exists_monic_aeval_arithmeticHecke_eq_zero_forall_norm_root_lt
#print axioms intermediateHecke_eigenvalue_sq_ne_prime_add_one_sq_mul
#print axioms oneHecke_eigenvalue_sq_ne_prime_add_one_sq_mul

end
end Paper60.OggPort
