import CheckRibetWeights
import Paper60.CMBridgeWork.RayArtin

/-! # Arithmetic Frobenius at split and inert primes in the CM field -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort.Ribet

open CMBridgeWork CMBridgeWork.IdealCharacters NumberField Ideal TauCeti
open scoped NumberField Classical Pointwise
noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

variable {K : Type} [Field K] [NumberField K] [Algebra K ℚbar] [IsScalarTower ℚ K ℚbar]
    {D : ℕ} (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

omit [Algebra K ℚbar] [IsScalarTower ℚ K ℚbar] in
/-- A nonzero prime ideal outside the auxiliary modulus lies over a
rational prime outside the same modulus. -/
theorem prime_below {R : Ideal (𝓞 K)} (hr : R.IsPrime) (hr0 : R ≠ ⊥)
    {n : ℕ} (h : R ⊔ span {(n : 𝓞 K)} = ⊤) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 K) ∈ R ∧ ¬ ℓ ∣ n := by
  have aux (m : ℕ) (h0 : m ≠ 0) (hm : (m : 𝓞 K) ∈ R) :
      ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 K) ∈ R := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hm1 : m ≠ 1 := by
        intro he; subst m
        exact hr.ne_top ((Ideal.eq_top_iff_one R).mpr (by simpa using hm))
      obtain ⟨ℓ,hℓ,t,ht⟩ := Nat.exists_prime_and_dvd hm1
      rw [ht, Nat.cast_mul] at hm
      rcases hr.mem_or_mem hm with hl | ht'
      · exact ⟨ℓ,hℓ,hl⟩
      · have ht0 : t ≠ 0 := by intro hz; simp [hz,h0] at ht
        exact ih t (by rw [ht]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero ht0) hℓ.one_lt)
          ht0 ht'
  obtain ⟨ℓ,hℓ,hm⟩ := aux (absNorm R) (absNorm_eq_zero_iff.not.mpr hr0) (absNorm_mem R)
  refine ⟨ℓ,hℓ,hm,fun hℓn => hr.ne_top ?_⟩
  exact top_unique (h ▸ sup_le le_rfl ((span_singleton_le_iff_mem R).mpr
    (R.mem_of_dvd (Nat.cast_dvd_cast hℓn) hm)))

omit [Algebra K ℚbar] [IsScalarTower ℚ K ℚbar] in
theorem pair_options {ℓ : ℕ} (hℓ : ℓ.Prime) {P Q : Ideal (𝓞 K)} (h : pairAt ℓ P Q)
    {R : Ideal (𝓞 K)} (hr : R.IsPrime) (hm : (ℓ : 𝓞 K) ∈ R) :
    R = P ∨ R = Q := by
  obtain ⟨hp,hq,_,np,nq,hf⟩ := h
  have hle := (span_singleton_le_iff_mem R).mpr hm
  rw [hf, hr.mul_le] at hle
  exact hle.imp
    (fun h => ((hp.isMaximal (absNorm_eq_zero_iff.not.mp (np.trans_ne hℓ.ne_zero))).eq_of_le
      hr.ne_top h).symm)
    (fun h => ((hq.isMaximal (absNorm_eq_zero_iff.not.mp (nq.trans_ne hℓ.ne_zero))).eq_of_le
      hr.ne_top h).symm)

/-- Transfer any prime above ℓ to any other by an absolute Galois element. -/
theorem exists_move_prime (hK : Module.finrank ℚ K = 2)
    {ℓ : ℕ} (hℓ : ℓ.Prime) {P Q : Ideal (𝓞 K)} (hp : P.IsPrime) (hq : Q.IsPrime)
    (hP : (ℓ : 𝓞 K) ∈ P) (hQ : (ℓ : 𝓞 K) ∈ Q) :
    ∃ t : Gal, ∀ x : 𝓞 K, x ∈ Q ↔ ∃ y : 𝓞 K, y ∈ P ∧
      t⁻¹ (algebraMap K ℚbar (x : K)) = algebraMap K ℚbar (y : K) := by
  let : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hz : Prime (ℓ : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have : P.LiesOver (span {(ℓ : ℤ)}) :=
    (liesOver_span_iff hp.ne_top hz).mpr (by simpa using hP)
  have : Q.LiesOver (span {(ℓ : ℤ)}) :=
    (liesOver_span_iff hq.ne_top hz).mpr (by simpa using hQ)
  obtain ⟨s,hs⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (span {(ℓ : ℤ)}) P Q (K ≃ₐ[ℚ] K)
  obtain ⟨u,hu⟩ := AlgEquiv.restrictNormalHom_surjective ℚbar s⁻¹
  refine ⟨u⁻¹, fun x => ?_⟩
  rw [← hs, mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ← u.restrictNormal_commutes K]
  change u.restrictNormal K = s⁻¹ at hu
  rw [hu]
  constructor
  · intro hm
    exact ⟨_, hm, rfl⟩
  · rintro ⟨y,hy,he⟩
    rwa [show s⁻¹ • x = y from NumberField.RingOfIntegers.ext ((algebraMap K ℚbar).injective he)]

theorem character_conjugate {s : U} (ψ : U →* kˣ) {t : Gal} (ht : t ∉ U)
    (hts : t * s.val * t⁻¹ ∈ U) :
    ψ ⟨_,hts⟩ = ψ (conjugate hd κ s) := by
  have he (r : Gal) (hr : r ∉ U) : cmSign hd κ r = -1 :=
    (Int.units_eq_one_or _).resolve_left (mt MonoidHom.mem_ker.mpr hr)
  let a : U := ⟨t * (other hd κ)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he t ht, he _ (other_outside hd κ)]
    simp⟩
  have eq : (⟨_,hts⟩ : U) = a * conjugate hd κ s * a⁻¹ := by
    apply Subtype.ext
    change t * s.val * t⁻¹ = (t * (other hd κ)⁻¹) * (other hd κ * s.val * (other hd κ)⁻¹) *
      (t * (other hd κ)⁻¹)⁻¹
    group
  rw [eq, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

end
#print axioms Paper60.OggPort.Ribet.prime_below
#print axioms Paper60.OggPort.Ribet.pair_options
#print axioms Paper60.OggPort.Ribet.exists_move_prime
#print axioms Paper60.OggPort.Ribet.character_conjugate

end Paper60.OggPort.Ribet
