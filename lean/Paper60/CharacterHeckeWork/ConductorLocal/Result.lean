import Paper60.CMBridgeWork.EvenCharacterTypes.Result

/-! # Stage ConductorLocal (parent C11)

The conductor of a Dirichlet character is local under the Chinese remainder theorem:
`v_p(cond ψ) = v_p(cond ψ_p)` for the CRT component `ψ_p` (`EvenCharacterTypes.localChar`).
See `HANDOFF.md`. -/

namespace Paper60.CharacterHeckeWork.ConductorLocal

open Paper60.CMBridgeWork.EvenCharacterTypes

noncomputable section

/-- Composition of reductions. -/
theorem castHom_castHom {a b c : ℕ} (h1 : b ∣ c) (h2 : a ∣ b) (h3 : a ∣ c) (x : ZMod c) :
    ZMod.castHom h2 (ZMod a) (ZMod.castHom h1 (ZMod b) x) = ZMod.castHom h3 (ZMod a) x := by
  rw [← RingHom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

/-- The components of `ZMod.equivPi` are the reductions. -/
theorem equivPi_apply {N : ℕ} (hN : N ≠ 0) (x : ZMod N) (q : N.primeFactors) :
    ZMod.equivPi N hN x q = ZMod.castHom (Nat.ordProj_dvd N q) _ x := by
  have : (Pi.evalRingHom (fun q : N.primeFactors ↦ ZMod ((q : ℕ) ^ N.factorization q)) q).comp
      (ZMod.equivPi N hN).toRingHom = ZMod.castHom (Nat.ordProj_dvd N q) _ := Subsingleton.elim _ _
  exact congr($this x)

theorem unitsEquivPi_apply (N : ℕ) [NeZero N] (w : (ZMod N)ˣ) (q : N.primeFactors) :
    (unitsEquivPi N w q).val =
      ZMod.castHom (Nat.ordProj_dvd N q) _ (w : ZMod N) := by
  simp [unitsEquivPi, MulEquiv.piUnits]

/-- The `q`-component of `localEmb N p v` is `v` at `q = p` and `1` elsewhere. -/
theorem localEmb_cast (N : ℕ) [NeZero N] (p : N.primeFactors)
    (v : (ZMod ((p : ℕ) ^ N.factorization p))ˣ) (q : N.primeFactors) :
    ZMod.castHom (Nat.ordProj_dvd N q) _ (localEmb N p v : ZMod N) =
      (Pi.mulSingle (M := fun q : N.primeFactors ↦ (ZMod ((q : ℕ) ^ N.factorization q))ˣ)
        p v q).val := by
  rw [← unitsEquivPi_apply]
  simp [localEmb]

/-- A unit that is `1` at every prime other than `p` is `localEmb` of its `p`-component. -/
theorem eq_localEmb (N : ℕ) [NeZero N] (p : N.primeFactors) (w : (ZMod N)ˣ)
    (h : ∀ q : N.primeFactors, q ≠ p →
      ZMod.castHom (Nat.ordProj_dvd N q) (ZMod ((q : ℕ) ^ N.factorization q)) (w : ZMod N) = 1) :
    w = localEmb N p (ZMod.unitsMap (Nat.ordProj_dvd N p) w) := by
  apply (unitsEquivPi N).injective
  funext q
  apply Units.ext
  rw [unitsEquivPi_apply, unitsEquivPi_apply, localEmb_cast]
  by_cases hq : q = p
  · subst hq
    simp [ZMod.unitsMap_val]
  · simpa [Pi.mulSingle_eq_of_ne hq] using h q hq

/-- CRT criterion: `x ≡ 1 (mod d)` iff `x ≡ 1 (mod q^{v_q d})` for every prime `q ∣ N`. -/
theorem castHom_eq_one_iff {N d : ℕ} [NeZero N] (hd : d ∣ N) (hd0 : d ≠ 0) (x : ZMod N) :
    ZMod.castHom hd (ZMod d) x = 1 ↔
      ∀ q ∈ N.primeFactors, ZMod.castHom ((Nat.ordProj_dvd d q).trans hd)
        (ZMod (q ^ d.factorization q)) x = 1 := by
  constructor
  · intro h q _
    rw [← castHom_castHom hd (Nat.ordProj_dvd d q), h, map_one]
  · intro h
    rw [← (ZMod.equivPi d hd0).injective.eq_iff, map_one]
    funext q
    rw [equivPi_apply, castHom_castHom, Pi.one_apply]
    have hq : (q : ℕ) ∈ N.primeFactors :=
      Nat.primeFactors_mono hd (Nat.pos_of_ne_zero (NeZero.ne N)).ne' q.2
    exact h q hq

theorem castHom_eq_one_congr {a b N : ℕ} (hab : a = b) (ha : a ∣ N) (hb : b ∣ N) (x : ZMod N) :
    ZMod.castHom ha (ZMod a) x = 1 ↔ ZMod.castHom hb (ZMod b) x = 1 := by
  subst hab
  rfl

/-- The CRT component `ψ_p` evaluated at `v` is `ψ (localEmb v)`. -/
theorem localChar_toUnitHom (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p ∈ N.primeFactors) (v : (ZMod (p ^ N.factorization p))ˣ) :
    (localChar N ψ.toUnitHom p).toUnitHom v = ψ.toUnitHom (localEmb N ⟨p, hp⟩ v) := by
  apply Units.ext
  simp [localChar, hp]

/-- `ψ_p` factors through `p ^ v_p(cond ψ)`, i.e. `cexp p ψ_p ≤ v_p(cond ψ)`. -/
theorem cexp_localChar_le (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p ∈ N.primeFactors) :
    cexp p (localChar N ψ.toUnitHom p) ≤ ψ.conductor.factorization p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hN0 : N ≠ 0 := NeZero.ne N
  have hc : ψ.conductor ∣ N := ψ.conductor_dvd_level
  have hc0 : ψ.conductor ≠ 0 := fun h ↦ hN0 (Nat.eq_zero_of_zero_dvd (h ▸ hc))
  have hjle : ψ.conductor.factorization p ≤ N.factorization p :=
    (Nat.factorization_le_iff_dvd hc0 hN0).2 hc p
  have : NeZero (p ^ N.factorization p) := ⟨pow_ne_zero _ hpr.ne_zero⟩
  rw [← factorsThrough_iff_cexp hpr _ hjle,
    DirichletCharacter.factorsThrough_iff_ker_unitsMap (Nat.pow_dvd_pow p hjle)]
  intro v hv
  rw [MonoidHom.mem_ker] at hv ⊢
  rw [localChar_toUnitHom N ψ hp]
  have hψ := (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := ψ) hc).1
    ψ.factorsThrough_conductor
  refine hψ ?_
  rw [MonoidHom.mem_ker, ZMod.unitsMap_def, ← Units.val_eq_one, Units.coe_map,
    MonoidHom.coe_ofClass, castHom_eq_one_iff hc hc0]
  intro q hq
  rw [← castHom_castHom (Nat.ordProj_dvd N q)
    (Nat.pow_dvd_pow q ((Nat.factorization_le_iff_dvd hc0 hN0).2 hc q))]
  have := localEmb_cast N ⟨p, hp⟩ v ⟨q, hq⟩
  simp only at this
  rw [this]
  by_cases hqp : q = p
  · subst hqp
    rw [Pi.mulSingle_eq_same]
    have hv' := congrArg Units.val hv
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one] at hv'
    exact hv'
  · have hne : (⟨q, hq⟩ : N.primeFactors) ≠ ⟨p, hp⟩ := fun h ↦ hqp (congrArg Subtype.val h)
    rw [Pi.mulSingle_eq_of_ne hne, Units.val_one, map_one]

/-- `ψ` factors through `N / p^(e - a)` with `a = cexp p ψ_p`, so `v_p(cond ψ) ≤ cexp p ψ_p`. -/
theorem le_cexp_localChar (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p ∈ N.primeFactors) :
    ψ.conductor.factorization p ≤ cexp p (localChar N ψ.toUnitHom p) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hN0 : N ≠ 0 := NeZero.ne N
  set e := N.factorization p with he
  set a := cexp p (localChar N ψ.toUnitHom p) with ha
  have hae : a ≤ e := (conductor_eq_pow hpr (localChar N ψ.toUnitHom p)).2
  have hpd : p ^ (e - a) ∣ N := (Nat.pow_dvd_pow p (Nat.sub_le e a)).trans (Nat.ordProj_dvd N p)
  set d := N / p ^ (e - a) with hd
  have hdN : d ∣ N := Nat.div_dvd_of_dvd hpd
  have hd0 : d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hpd)
    (pow_pos hpr.pos _)).ne'
  have hdfac : ∀ q, d.factorization q = N.factorization q - (if q = p then e - a else 0) := by
    intro q
    rw [hd, Nat.factorization_div hpd, hpr.factorization_pow, Finsupp.tsub_apply,
      Finsupp.single_apply]
    by_cases hq : q = p
    · subst hq; simp
    · simp [hq, Ne.symm hq]
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hpr.ne_zero⟩
  have hfac : ψ.FactorsThrough d := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := ψ) hdN]
    intro w hw
    rw [MonoidHom.mem_ker, ZMod.unitsMap_def, ← Units.val_eq_one, Units.coe_map,
      MonoidHom.coe_ofClass, castHom_eq_one_iff hdN hd0] at hw
    rw [MonoidHom.mem_ker]
    have hw' := eq_localEmb N ⟨p, hp⟩ w (fun q hq ↦ by
      have hqp : (q : ℕ) ≠ p := fun h ↦ hq (Subtype.ext h)
      refine (castHom_eq_one_congr ?_ _ _ _).1 (hw q q.2)
      rw [hdfac]
      simp [hqp])
    rw [hw', ← localChar_toUnitHom N ψ hp]
    have hloc := (DirichletCharacter.factorsThrough_iff_ker_unitsMap
      (χ := localChar N ψ.toUnitHom p)
      (Nat.pow_dvd_pow p hae)).1
      ((factorsThrough_iff_cexp hpr (localChar N ψ.toUnitHom p) hae).2 le_rfl)
    refine hloc ?_
    rw [MonoidHom.mem_ker, ZMod.unitsMap_def, ← Units.val_eq_one, Units.coe_map,
      MonoidHom.coe_ofClass, ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass,
      castHom_castHom _ _ ((Nat.pow_dvd_pow p hae).trans (Nat.ordProj_dvd N p))]
    refine (castHom_eq_one_congr ?_ _ _ _).1 (hw p hp)
    rw [hdfac]
    simp only [ite_true]
    congr 1
    omega
  have hcd : ψ.conductor ∣ d := by
    rwa [← DirichletCharacter.mem_conductorSet_iff,
      DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ hdN] at hfac
  have := (Nat.factorization_le_iff_dvd
    (fun h ↦ hd0 (Nat.eq_zero_of_zero_dvd (h ▸ hcd))) hd0).2 hcd p
  rw [hdfac] at this
  simp only [ite_true] at this
  omega

/-- **ConductorLocal.** For every Dirichlet character `ψ` modulo `N` and every prime `p ∣ N`,
`v_p(cond ψ) = v_p(cond ψ_p)`, where `ψ_p` is the CRT component of `ψ`. -/
theorem result : Paper60.CMBridgeWork.EvenCharacterTypes.ConductorLocal := by
  intro N _ ψ p hp
  exact le_antisymm (le_cexp_localChar N ψ hp) (cexp_localChar_le N ψ hp)

/-- Downstream use: DimensionBridge's `B(χ)` (global conductor valuations) equals the semantic
local `B(χ)` of EvenCharacterTypes, unconditionally. -/
theorem B_eq_BSem (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ) :
    Paper60.CMBridgeWork.EvenCharacterTypes.B N χ = BSem N χ :=
  Paper60.CMBridgeWork.EvenCharacterTypes.B_eq_BSem result N χ

end

end Paper60.CharacterHeckeWork.ConductorLocal
