import CheckConductorCharacter
import CheckDirichletTwistConductorAttachment
import CheckPrimitiveDirichletTwistConverse
import CheckConductorLocalize

/-! # The conductor of a scalar twist between primitive Tate packets

The native Frobenius trace and determinant both contain the inverse diamond.
Consequently a scalar twist from the first arithmetic packet to the second
gives a classical twist from the second form to the first, by the same
character. The two primitive levels need only divide the ambient level.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Conductor

open AlgebraicCurve ModularCurve Paper60.OggHecke Polynomial Representation ModularFormClass
open scoped TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

/-- Read the two scalar factors in the trace and determinant of a rank-two twist. -/
private theorem trace_det_equiv {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] (ρ : Representation k Gal V)
    (σ : Representation k Gal W) (hV : Module.finrank k V = 2)
    (χ : Gal →* kˣ) (e : (scalarTwist ρ χ).Equiv σ) (s : Gal) :
    LinearMap.trace k W (σ s) = (χ s : k) * LinearMap.trace k V (ρ s) ∧
    LinearMap.det (σ s) = (χ s : k) ^ 2 * LinearMap.det (ρ s) := by
  have he : e.toLinearEquiv.conj (scalarTwist ρ χ s) = σ s := by
    ext w
    have hw := IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap s (e.symm w)
    change e ((scalarTwist ρ χ s) (e.symm w)) = σ s (e (e.symm w)) at hw
    change e ((scalarTwist ρ χ s) (e.symm w)) = σ s w
    simpa only [e.apply_symm_apply] using hw
  have hd := LinearMap.det_conj (scalarTwist ρ χ s) e.toLinearEquiv
  change LinearMap.det (e.toLinearEquiv.conj (scalarTwist ρ χ s)) = _ at hd
  rw [← he, LinearMap.trace_conj', hd, scalarTwist_apply, map_smul, smul_eq_mul,
    LinearMap.det_smul, hV]
  exact ⟨rfl, rfl⟩

private theorem remove_inverse_diamonds {a b d e x q : ℂ} (hd : d ≠ 0) (he : e ≠ 0)
    (hx : x ≠ 0) (hq : q ≠ 0) (ht : b / e = x * (a / d))
    (hdet : q / e = x ^ 2 * (q / d)) : a = x * b ∧ d = e * x ^ 2 := by
  have hd' : d = e * x ^ 2 := by
    field_simp at hdet
    linear_combination hdet
  refine ⟨?_, hd'⟩
  rw [hd'] at ht
  field_simp at ht
  linear_combination -ht

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] {hS : S.Finite}
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "Packet" => IntermediateTatePrimitivePacket
  (M := M) (H := H) (S := S) (p := p) (k := k) hS

/-- At every good prime, the primitive block of a packet has the native
trace and determinant computed with its own classical nebentypus. -/
theorem packet_frobenius {a : I} (P : Packet a) (τ : k →+* ℂ)
    (hτ : ∀ j, primitivePacket M S P.level_dvd P.nebentypus P.form j = τ (a.val j))
    {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) (hqM : ¬ q ∣ M) (hqp : q ≠ p)
    (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime q) (s : Gal)
    (hs : A.IsFrobeniusAt s q) :
    τ (LinearMap.trace k P.Space (P.rep s)) = qCoeff P.form q / P.nebentypus (q : ZMod P.level) ∧
    τ (LinearMap.det (A := k) (M := P.Space) (P.rep s)) =
      (q : ℂ) / P.nebentypus (q : ZMod P.level) := by
  let _ : AddCommGroup P.Space := Submodule.addCommGroup _
  let _ : FiniteDimensional k P.Space := Module.finite_of_finrank_pos
    (by rw [P.finrank_space]; decide)
  have hqL : ¬ q ∣ P.level := fun hd => hqM (hd.trans P.level_dvd)
  have hqS₀ : q ∉ oldformLowerOmissions M S := fun h =>
    h.elim hqS (fun h => hqM (Nat.dvd_of_mem_primeFactors h))
  let t := P.lowerEigencharacter.val (.inl ⟨q, hq, hqL, hqS₀⟩)
  let d := P.lowerEigencharacter.val (.inr (ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqL)))
  have ht : τ t = qCoeff P.form q := by
    have hh := oldformLowerEigencharacter_apply H S p k P.level_dvd P.isPrimitive
      hS P.trivialOnSubgroup P.specialization (.inl ⟨q, hq, hqM, hqS⟩)
    rw [P.eigencharacter_eq] at hh
    exact (congrArg τ hh).trans (hτ _).symm
  have hd : τ d = P.nebentypus (q : ZMod P.level) := by
    let u := ZMod.unitOfCoprime q (hq.coprime_iff_not_dvd.mpr hqM)
    have hh := oldformLowerEigencharacter_apply H S p k P.level_dvd P.isPrimitive
      hS P.trivialOnSubgroup P.specialization (.inr u)
    dsimp only [u] at hh
    rw [oldformLowerGenerator_primeDiamond, P.eigencharacter_eq] at hh
    refine ((congrArg τ hh).trans (hτ (.inr u)).symm).trans ?_
    rw [primitivePacket, DirichletCharacter.changeLevel_eq_cast_of_dvd]
    simp only [u, ZMod.coe_unitOfCoprime, ZMod.cast_natCast P.level_dvd]
  have hc := intermediateTateEigenrepresentation_charpoly_frobenius P.level
    (H.map (ZMod.unitsMap P.level_dvd)) (oldformLowerOmissions M S) p k P.lowerEigencharacter
    1 (by simpa only [mul_one] using P.finrank_space) hq hqS₀ hqL hqp A hA s hs
  change LinearMap.charpoly (R := k) (M := P.Space) (P.rep s) =
      (X ^ 2 - C (t / d) * X + C ((q : k) / d)) ^ 1 at hc
  rw [pow_one] at hc
  obtain ⟨htr, hdet⟩ := trace_det_of_rankTwo_charpoly (V := P.Space) (P.rep s)
    (t / d) ((q : k) / d) P.finrank_space hc
  rw [htr, hdet, map_div₀, map_div₀, map_natCast τ, ht, hd]
  exact ⟨rfl, rfl⟩

variable {a b : IntermediateTateEigencharacters M H S p k}
  (P : IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)
  (Q : IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS b) (τ : k →+* ℂ)
  (hP : ∀ j, primitivePacket M S P.level_dvd P.nebentypus P.form j = τ (a.val j))
  (hQ : ∀ j, primitivePacket M S Q.level_dvd Q.nebentypus Q.form j = τ (b.val j))
  (χ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* kˣ)
  (he : Nonempty (Representation.Equiv (V := P.Space) (W := Q.Space)
    (scalarTwist (V := P.Space) P.rep χ) Q.rep))

include hP hQ he in
/-- The good coefficients and diamond eigenvalues of the two classical
forms differ by the scalar character and its square, in reverse order. -/
theorem packet_coefficients {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) (hqM : ¬ q ∣ M)
    (hqp : q ≠ p) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime q) (s : Gal)
    (hs : A.IsFrobeniusAt s q) :
    qCoeff P.form q = τ (χ s : k) * qCoeff Q.form q ∧
    P.nebentypus (q : ZMod P.level) = Q.nebentypus (q : ZMod Q.level) * τ (χ s : k) ^ 2 := by
  let _ : AddCommGroup P.Space := Submodule.addCommGroup _
  let _ : AddCommGroup Q.Space := Submodule.addCommGroup _
  let _ : FiniteDimensional k Q.Space := Module.finite_of_finrank_pos
    (by rw [Q.finrank_space]; decide)
  let _ : FiniteDimensional k P.Space := Module.finite_of_finrank_pos
    (by rw [P.finrank_space]; decide)
  obtain ⟨ht, hd⟩ := trace_det_equiv (V := P.Space) (W := Q.Space)
    P.rep Q.rep P.finrank_space χ he.some s
  obtain ⟨htP, hdP⟩ := packet_frobenius P τ hP hq hqS hqM hqp A hA s hs
  obtain ⟨htQ, hdQ⟩ := packet_frobenius Q τ hQ hq hqS hqM hqp A hA s hs
  have hn {n : ℕ} (hn : n ∣ M) (ε : DirichletCharacter ℂ n) : ε (q : ZMod n) ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr ((ZMod.isUnit_iff_coprime _ _).mpr
      ((hq.coprime_iff_not_dvd.mpr hqM).coprime_dvd_right hn))
  apply remove_inverse_diamonds (hn P.level_dvd P.nebentypus)
    (hn Q.level_dvd Q.nebentypus)
    ((_root_.map_ne_zero τ).mpr (χ s).ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero)
  · rw [← htQ, ht, map_mul, htP]
  · rw [← hdQ, hd, map_mul, map_pow, hdP]

include hP hQ he in
/-- The scalar character, once expressed as a Dirichlet character, twists
the second classical newform to the first, with exact primitive level. -/
theorem packet_twist_level {m : ℕ} [NeZero m] (κm : CyclotomicField m ℚ →ₐ[ℚ] ℚbar)
    (ψ : DirichletCharacter ℂ m)
    (hψ : ψ.toUnitHom.comp (levelCyclotomicCharacter m κm) =
      (Units.map τ.toMonoidHom).comp χ) :
    ∃ F : HeckeRing.GL2.Newform Q.level 2, F.toCuspForm = Q.form ∧
      P.level = F.primitiveTwistLevel ψ ∧
      (⇑P.form : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm := by
  classical
  let B := insert p hS.toFinset
  let L := M * m
  have : NeZero L := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne m)⟩
  have hm : m ∣ L := dvd_mul_left _ _
  have hM : M ∣ L := dvd_mul_right _ _
  have hgood (q : ℕ) (hq : q.Prime) (hc : q.Coprime L) (hB : q ∉ B) :
      qCoeff P.form q = ψ (q : ZMod m) * qCoeff Q.form q ∧
      P.nebentypus (q : ZMod P.level) =
        Q.nebentypus (q : ZMod Q.level) * ψ (q : ZMod m) ^ 2 := by
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨A, s, hA, hs⟩ := ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨q, hq⟩
    have hqS : q ∉ S := fun h => hB (Finset.mem_insert_of_mem (hS.mem_toFinset.mpr h))
    have hqp : q ≠ p := fun h => hB (h ▸ Finset.mem_insert_self _ _)
    have hv : τ (χ s : k) = ψ (q : ZMod m) :=
      galoisCharacter_of_isFrobeniusAt_of_primitiveDirichletCharacter
        _ κm ψ hψ (hq.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hm)) A hA s hs
    rw [← hv]
    exact packet_coefficients P Q τ hP hQ χ he hq hqS
      (hq.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hM)) hqp A hA s hs
  have hneb : DirichletCharacter.changeLevel (P.level_dvd.trans hM) P.nebentypus =
      DirichletCharacter.changeLevel (Q.level_dvd.trans hM) Q.nebentypus *
        (DirichletCharacter.changeLevel hm ψ) ^ 2 := by
    apply DirichletCharacter.eq_iff_eventually_apply_prime_eq.mpr
    filter_upwards [B.eventually_cofinite_notMem, L.primeFactors.eventually_cofinite_notMem]
      with q hB hL hq
    have hc := hq.coprime_iff_not_dvd.mpr fun h => hL (Nat.mem_primeFactors.mpr ⟨hq, h, NeZero.ne L⟩)
    simpa only [pow_two, MulChar.mul_apply, DirichletCharacter.changeLevel_natCast_of_coprime _ _ hc]
      using (hgood q hq hc hB).2
  obtain ⟨F, hF, _, hlevel, hform⟩ := tauceti_primitiveTwist_level_eq_of_flt_primitivePackets
    Q.isPrimitive P.isPrimitive ψ (Q.level_dvd.trans hM) hm (P.level_dvd.trans hM) hneb B
      (fun q hq hc hB => (hgood q hq hc hB).1)
  exact ⟨F, hF, hlevel, hform⟩

include hP hQ he in
/-- The kernel inclusion for a scalar twist with open kernel, conditional
only on the analytic lower bound for twists of prime-power conductor. -/
theorem packet_ker_le (h : PrimePowerBound) (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)
    (hop : IsOpen (χ.ker : Set Gal)) : (levelCyclotomicCharacter M κ).ker ≤ χ.ker := by
  let χC := (Units.map τ.toMonoidHom).comp χ
  have hker : χ.ker ≤ χC.ker := by
    intro s hs
    change Units.map τ.toMonoidHom (χ s) = 1
    rw [MonoidHom.mem_ker.mp hs, map_one]
  obtain ⟨m, hm, κm, ψ, _, hψ⟩ :=
    exists_primitiveDirichletCharacter_of_open_ker χC (Subgroup.isOpen_mono hker hop)
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨F, _, hlevel, _⟩ := packet_twist_level P Q τ hP hQ χ he κm ψ hψ
  have hT : F.primitiveTwistLevel ψ ∣ M := hlevel ▸ P.level_dvd
  have hcond := conductor_dvd_of_primePowerBound h F ψ Q.level_dvd hT
  have hincl := levelCyclotomicCharacter_ker_le_of_dirichlet_conductor_dvd
    (RingHom.id ℂ) κ κm ψ hcond
  intro s hs
  have h1 := MonoidHom.mem_ker.mp (hincl hs)
  rw [MonoidHom.mem_ker]
  apply Units.ext
  apply τ.injective
  rw [Units.val_one, map_one]
  have hv := DFunLike.congr_fun hψ s
  change ψ.toUnitHom (levelCyclotomicCharacter m κm s) = Units.map τ.toMonoidHom (χ s) at hv
  change (Units.map τ.toMonoidHom (χ s) : ℂˣ).val = 1
  rw [← hv]
  exact congrArg Units.val h1

#print axioms packet_frobenius
#print axioms packet_coefficients
#print axioms packet_twist_level
#print axioms packet_ker_le

/-- The factorization used for descent in Corollary 3.4, for all primitive
levels dividing the ambient level, with the same complex specialization. -/
theorem strongTwistsFactor_of_primePowerBound [TopologicalSpace k] [T2Space k]
    [IsTopologicalRing k] (h : PrimePowerBound)
    (R : (a : I) → Packet a)
    (hc : Continuous (algebraMap ℤ_[p] k)) (τ : k →+* ℂ)
    (hτ : ∀ a j, primitivePacket M S (R a).level_dvd (R a).nebentypus (R a).form j = τ (a.val j))
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) : StrongTwistsFactor R κ := by
  intro a b _ _ χ he
  exact packet_ker_le (R a) (R b) τ (hτ a) (hτ b) χ he h κ
    (isOpen_ker_of_packet_equiv R hc a b χ he)

#print axioms strongTwistsFactor_of_primePowerBound

end

end Paper60.OggPort.Conductor
