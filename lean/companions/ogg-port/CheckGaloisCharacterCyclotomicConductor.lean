import CheckGaloisCharacterCyclotomic

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Paper60.OggPort

open Paper60.OggHecke

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)

private theorem levelPrimitiveRoot (n : ℕ) [NeZero n] : IsPrimitiveRoot (levelCyclotomicRoot n) n := by
  letI : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  exact IsCyclotomicExtension.zeta_spec n ℚ (CyclotomicField n ℚ)

/-- Cyclotomic restriction to a divisor of the level is reduction of units.
The embeddings of the two cyclotomic fields may be chosen independently. -/
theorem levelCyclotomicCharacter_unitsMap {n m : ℕ} [NeZero n] [NeZero m] (hnm : n ∣ m)
    (κn : CyclotomicField n ℚ →ₐ[ℚ] ℚbar) (κm : CyclotomicField m ℚ →ₐ[ℚ] ℚbar) :
    (ZMod.unitsMap hnm).comp (levelCyclotomicCharacter m κm) = levelCyclotomicCharacter n κn := by
  apply MonoidHom.ext
  intro s
  let d := levelCyclotomicCharacter m κm s
  let z := κn (levelCyclotomicRoot n)
  let μ := κm (levelCyclotomicRoot m)
  have hz : IsPrimitiveRoot z n := (levelPrimitiveRoot n).map_of_injective κn.injective
  have hμ : IsPrimitiveRoot μ m := (levelPrimitiveRoot m).map_of_injective κm.injective
  have hnm' := hnm
  obtain ⟨e, heq⟩ := hnm'
  have he : e ≠ 0 := fun h => (NeZero.ne m) (by rw [heq, h, mul_zero])
  have hdiv : e ∣ m := ⟨n, heq.trans (mul_comm n e)⟩
  have hquot : m / e = n := by rw [heq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero he)]
  let ν := μ ^ e
  have hν : IsPrimitiveRoot ν n := hquot ▸ hμ.pow_of_dvd he hdiv
  obtain ⟨i, -, hi⟩ := hν.eq_pow_of_pow_eq_one hz.pow_eq_one
  have hsμ : s μ = μ ^ (d : ZMod m).val := (levelCyclotomicCharacter_eq_iff m κm s d).mp rfl
  have hsν : s ν = ν ^ (d : ZMod m).val := by
    simp only [ν, map_pow, hsμ, ← pow_mul, mul_comm e]
  have hsz : s z = z ^ (d : ZMod m).val := by
    rw [← hi, map_pow, hsν]
    simp only [← pow_mul, mul_comm]
  have hmod (a : ℕ) : z ^ (a % n) = z ^ a := by
    conv_rhs => rw [← Nat.mod_add_div a n]
    rw [pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  have hd : ((ZMod.unitsMap hnm d : (ZMod n)ˣ) : ZMod n) = ((d : ZMod m).val : ZMod n) := by
    rw [ZMod.unitsMap_val]
    conv_lhs => rw [← ZMod.natCast_zmod_val (d : ZMod m)]
    exact ZMod.cast_natCast hnm _
  change ZMod.unitsMap hnm d = levelCyclotomicCharacter n κn s
  symm
  apply (levelCyclotomicCharacter_eq_iff n κn s (ZMod.unitsMap hnm d)).mpr
  change s z = z ^ (((ZMod.unitsMap hnm d : (ZMod n)ˣ) : ZMod n).val)
  rw [hd, ZMod.val_natCast, hmod, hsz]

variable {k : Type} [Field k]

/-- The cyclotomic level of an arithmetic Galois character can be reduced to
the conductor of its Dirichlet character. -/
theorem exists_primitiveDirichletCharacter_of_open_ker (χ : Gal →* kˣ)
    (hχ : IsOpen (χ.ker : Set Gal)) :
    ∃ (n : ℕ) (hn : 0 < n) (κ : CyclotomicField n ℚ →ₐ[ℚ] ℚbar) (ε : DirichletCharacter k n),
      ε.IsPrimitive ∧ (letI : NeZero n := ⟨hn.ne'⟩; ε.toUnitHom.comp (levelCyclotomicCharacter n κ) = χ) := by
  obtain ⟨m, hm, κm, η, hη⟩ := exists_galoisCharacter_factor_levelCyclotomic χ hχ
  letI : NeZero m := ⟨hm.ne'⟩
  let εm : DirichletCharacter k m := MulChar.ofUnitHom η
  let n := εm.conductor
  letI : NeZero n := ⟨εm.conductor_ne_zero⟩
  let κn : CyclotomicField n ℚ →ₐ[ℚ] ℚbar := IsAlgClosed.lift
  let ε := εm.primitiveCharacter
  let hnm : n ∣ m := εm.conductor_dvd_level
  have hε : ε.toUnitHom.comp (ZMod.unitsMap hnm) = η := by
    rw [← DirichletCharacter.changeLevel_toUnitHom]
    change (DirichletCharacter.changeLevel εm.conductor_dvd_level εm.primitiveCharacter).toUnitHom = η
    rw [εm.changeLevel_primitiveCharacter]
    simp only [εm, MulChar.ofUnitHom_eq, MulChar.toUnitHom_eq, Equiv.apply_symm_apply]
  refine ⟨n, NeZero.pos n, κn, ε, εm.primitiveCharacter_isPrimitive, ?_⟩
  rw [← levelCyclotomicCharacter_unitsMap hnm κn κm, ← MonoidHom.comp_assoc, hε, hη]

/-- Primitivity makes the level independent of the chosen cyclotomic
embedding and of the initial auxiliary level in Kronecker–Weber. -/
theorem primitiveDirichletCharacter_level_eq_of_galoisCharacter
    (χ : Gal →* kˣ) {n m : ℕ} [NeZero n] [NeZero m]
    (κn : CyclotomicField n ℚ →ₐ[ℚ] ℚbar) (κm : CyclotomicField m ℚ →ₐ[ℚ] ℚbar)
    (ε : DirichletCharacter k n) (ψ : DirichletCharacter k m)
    (hεp : ε.IsPrimitive) (hψp : ψ.IsPrimitive)
    (hε : ε.toUnitHom.comp (levelCyclotomicCharacter n κn) = χ)
    (hψ : ψ.toUnitHom.comp (levelCyclotomicCharacter m κm) = χ) : n = m := by
  let l := n.lcm m
  letI : NeZero l := ⟨Nat.lcm_ne_zero (NeZero.ne n) (NeZero.ne m)⟩
  let κl : CyclotomicField l ℚ →ₐ[ℚ] ℚbar := IsAlgClosed.lift
  let hn : n ∣ l := Nat.dvd_lcm_left n m
  let hm : m ∣ l := Nat.dvd_lcm_right n m
  have hεl : (DirichletCharacter.changeLevel hn ε).toUnitHom.comp (levelCyclotomicCharacter l κl) = χ := by
    rw [DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_assoc,
      levelCyclotomicCharacter_unitsMap hn κn κl, hε]
  have hψl : (DirichletCharacter.changeLevel hm ψ).toUnitHom.comp (levelCyclotomicCharacter l κl) = χ := by
    rw [DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_assoc,
      levelCyclotomicCharacter_unitsMap hm κm κl, hψ]
  have hEq : DirichletCharacter.changeLevel hn ε = DirichletCharacter.changeLevel hm ψ := by
    apply (DirichletCharacter.toUnitHom_inj _ _).mp
    apply MonoidHom.ext
    intro d
    obtain ⟨s, rfl⟩ := levelCyclotomicCharacter_surjective l κl d
    exact DFunLike.congr_fun (hεl.trans hψl.symm) s
  have hcond := congrArg DirichletCharacter.conductor hEq
  rw [DirichletCharacter.conductor_changeLevel _ hn, DirichletCharacter.conductor_changeLevel _ hm] at hcond
  exact hεp.symm.trans (hcond.trans hψp)

/-- Triviality of the primitive Dirichlet character is detected by its
arithmetic Galois character. -/
theorem dirichletCharacter_eq_one_iff_galoisCharacter_eq_one (χ : Gal →* kˣ)
    {n : ℕ} [NeZero n] (κ : CyclotomicField n ℚ →ₐ[ℚ] ℚbar) (ε : DirichletCharacter k n)
    (hε : ε.toUnitHom.comp (levelCyclotomicCharacter n κ) = χ) : ε = 1 ↔ χ = 1 := by
  constructor
  · intro h
    rw [← hε, h]
    apply MonoidHom.ext
    intro s
    apply Units.val_injective
    rw [MonoidHom.comp_apply, MulChar.coe_toUnitHom, MulChar.one_apply_coe, MonoidHom.one_apply, Units.val_one]
  · intro h
    apply MulChar.ext
    intro d
    obtain ⟨s, rfl⟩ := levelCyclotomicCharacter_surjective n κ d
    have hs := congrArg (fun u : kˣ => (u : k)) (DFunLike.congr_fun (hε.trans h) s)
    rw [MonoidHom.comp_apply, MulChar.coe_toUnitHom, MonoidHom.one_apply, Units.val_one] at hs
    rw [MulChar.one_apply_coe]
    exact hs

/-- Arithmetic Frobenius outside the conductor evaluates the corresponding
Dirichlet character at the underlying rational prime. -/
theorem galoisCharacter_of_isFrobeniusAt_of_primitiveDirichletCharacter
    (χ : Gal →* kˣ) {n : ℕ} [NeZero n] (κ : CyclotomicField n ℚ →ₐ[ℚ] ℚbar)
    (ε : DirichletCharacter k n) (hε : ε.toUnitHom.comp (levelCyclotomicCharacter n κ) = χ)
    {q : ℕ} [Fact q.Prime] (hq : ¬ q ∣ n) (A : ValuationSubring ℚbar) (hA : A.LiesOverPrime q)
    (s : Gal) (hs : A.IsFrobeniusAt s q) : (χ s : k) = ε (q : ZMod n) := by
  have he := DFunLike.congr_fun hε s
  rw [MonoidHom.comp_apply, levelCyclotomicCharacter_of_isFrobeniusAt n κ hq A hA s hs] at he
  calc
    (χ s : k) = (ε.toUnitHom (primeDiamond hq) : k) := congrArg (fun u : kˣ => (u : k)) he.symm
    _ = ε (q : ZMod n) := by rw [MulChar.coe_toUnitHom]; exact congrArg ε (ZMod.coe_unitOfCoprime _ _)

/-- A continuous finite-order arithmetic Galois character has a primitive
Dirichlet character whose conductor gives its cyclotomic level. -/
theorem exists_primitiveDirichletCharacter_of_finiteOrder [TopologicalSpace k] [T1Space k]
    (χ : Gal →* kˣ) (hχ : Continuous (fun s : Gal => (χ s : k)))
    (m : ℕ) (hm : 0 < m) (hpow : ∀ s, χ s ^ m = 1) :
    ∃ (n : ℕ) (hn : 0 < n) (κ : CyclotomicField n ℚ →ₐ[ℚ] ℚbar) (ε : DirichletCharacter k n),
      ε.IsPrimitive ∧ (letI : NeZero n := ⟨hn.ne'⟩; ε.toUnitHom.comp (levelCyclotomicCharacter n κ) = χ) :=
  exists_primitiveDirichletCharacter_of_open_ker χ (isOpen_galoisCharacter_ker_of_finiteOrder χ hχ m hm hpow)

/-- A continuous quadratic Galois character gives a primitive quadratic
Dirichlet character, allowing the trivial character at conductor one. -/
theorem exists_primitiveQuadraticDirichletCharacter [TopologicalSpace k] [T1Space k]
    (χ : Gal →* kˣ) (hχ : Continuous (fun s : Gal => (χ s : k))) (hpow : ∀ s, χ s ^ 2 = 1) :
    ∃ (n : ℕ) (hn : 0 < n) (κ : CyclotomicField n ℚ →ₐ[ℚ] ℚbar) (ε : DirichletCharacter k n),
      ε.IsPrimitive ∧ ε ^ 2 = 1 ∧
        (letI : NeZero n := ⟨hn.ne'⟩; ε.toUnitHom.comp (levelCyclotomicCharacter n κ) = χ) := by
  obtain ⟨n, hn, κ, ε, hεprim, hε⟩ := exists_primitiveDirichletCharacter_of_finiteOrder χ hχ 2 (by decide) hpow
  letI : NeZero n := ⟨hn.ne'⟩
  refine ⟨n, hn, κ, ε, hεprim, ?_, hε⟩
  apply MulChar.ext
  intro u
  obtain ⟨s, rfl⟩ := levelCyclotomicCharacter_surjective n κ u
  have hs := DFunLike.congr_fun hε s
  rw [MonoidHom.comp_apply] at hs
  have hEval : ε (levelCyclotomicCharacter n κ s : ZMod n) = (χ s : k) :=
    (MulChar.coe_toUnitHom ε _).symm.trans (congrArg (fun u : kˣ => (u : k)) hs)
  have hs' := congrArg (fun v : kˣ => (v : k)) (hpow s)
  rw [pow_two, MulChar.mul_apply, hEval, MulChar.one_apply_coe]
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, pow_two, Units.val_mul] using hs'

#print axioms levelCyclotomicCharacter_unitsMap
#print axioms exists_primitiveDirichletCharacter_of_open_ker
#print axioms primitiveDirichletCharacter_level_eq_of_galoisCharacter
#print axioms dirichletCharacter_eq_one_iff_galoisCharacter_eq_one
#print axioms galoisCharacter_of_isFrobeniusAt_of_primitiveDirichletCharacter
#print axioms exists_primitiveDirichletCharacter_of_finiteOrder
#print axioms exists_primitiveQuadraticDirichletCharacter

end
end Paper60.OggPort
