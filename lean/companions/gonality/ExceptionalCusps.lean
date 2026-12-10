import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

/-! Primitive cusp columns at level 630 with the conductor-five level action. -/

namespace Paper60.ExceptionalCusps

/-- CRT decomposition, with the conductor-five factor in the third component. -/
def crt : ZMod 630 ≃+* ZMod 2 × ZMod 9 × ZMod 5 × ZMod 7 :=
  (ZMod.chineseRemainder (m := 2) (n := 315) (by decide)).trans <|
    (RingEquiv.refl (ZMod 2)).prodCongr <|
      (ZMod.chineseRemainder (m := 9) (n := 35) (by decide)).trans <|
        (RingEquiv.refl (ZMod 9)).prodCongr <|
          ZMod.chineseRemainder (m := 5) (n := 7) (by decide)

def reductionFive : ZMod 630 →+* ZMod 5 :=
  (RingHom.fst _ _).comp ((RingHom.snd _ _).comp ((RingHom.snd _ _).comp crt.toRingHom))

/-- The diagonal subgroup is the inverse image of the squares mod 5. The squares
in the unit group mod 5 are exactly the roots of `x^2 = 1`. -/
def deltaFive : Subgroup (ZMod 630)ˣ where
  carrier := {d | reductionFive (d : ZMod 630) ^ 2 = 1}
  one_mem' := by change reductionFive 1 ^ 2 = 1; simp
  mul_mem' {a b} ha hb := by
    change reductionFive ((a : ZMod 630) * (b : ZMod 630)) ^ 2 = 1
    change reductionFive (a : ZMod 630) ^ 2 = 1 at ha
    change reductionFive (b : ZMod 630) ^ 2 = 1 at hb
    rw [map_mul, mul_pow, ha, hb, mul_one]
  inv_mem' {a} ha := by
    change reductionFive (↑a⁻¹ : ZMod 630) ^ 2 = 1
    change reductionFive (a : ZMod 630) ^ 2 = 1 at ha
    have h := congrArg (fun x : ZMod 5 => x ^ 2)
      (map_mul reductionFive (↑a⁻¹ : ZMod 630) (a : ZMod 630))
    rw [Units.inv_mul, map_one, mul_pow, ha, mul_one] at h
    exact h.symm

theorem reductionFive_eq_castHom :
    reductionFive = ZMod.castHom (by decide : 5 ∣ 630) (ZMod 5) := by
  ext x
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]

theorem neg_one_mem_deltaFive : (-1 : (ZMod 630)ˣ) ∈ deltaFive := by
  change reductionFive (-1) ^ 2 = 1
  simp

private def squareReduction : (ZMod 630)ˣ →* (ZMod 5)ˣ :=
  (powMonoidHom 2).comp (Units.map reductionFive.toMonoidHom)

private theorem deltaFive_eq_ker : deltaFive = squareReduction.ker := by
  ext d
  change reductionFive (d : ZMod 630) ^ 2 = 1 ↔ squareReduction d = 1
  constructor
  · intro h
    apply Units.ext
    exact h
  · intro h
    exact congrArg (fun u : (ZMod 5)ˣ => (u : ZMod 5)) h

theorem deltaFive_index : deltaFive.index = 2 := by
  rw [deltaFive_eq_ker, Subgroup.index_ker]
  change ((squareReduction.range : Set (ZMod 5)ˣ)).ncard = 2
  have hr : (squareReduction.range : Set (ZMod 5)ˣ) = {1, -1} := by
    ext x
    change (∃ d, squareReduction d = x) ↔ x ∈ ({1, -1} : Set (ZMod 5)ˣ)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨d, rfl⟩
      have h : ∀ a : ZMod 5, a ≠ 0 → a ^ 2 = 1 ∨ a ^ 2 = -1 := by decide +kernel
      let v := Units.map reductionFive.toMonoidHom d
      let _ : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide +kernel⟩⟩
      have hv : (v : ZMod 5) ≠ 0 := v.ne_zero
      exact (h _ hv).imp Units.ext Units.ext
    · rintro (rfl | rfl)
      · exact ⟨1, map_one _⟩
      · let d : (ZMod 630)ˣ := ⟨17, 593, by decide +kernel, by decide +kernel⟩
        refine ⟨d, Units.ext ?_⟩
        change reductionFive (17 : ZMod 630) ^ 2 = -1
        rw [map_ofNat]
        decide +kernel
  rw [hr]
  exact Set.ncard_pair (by decide +kernel)

def CuspLabel := Fin 2 × Fin 4 × Fin 4 × Fin 2
deriving Fintype, DecidableEq

private def r2 (i : Fin 2) : ZMod 2 × ZMod 2 :=
  ![(0, 1), (1, 0)] i

private def r9 (i : Fin 4) : ZMod 9 × ZMod 9 :=
  ![(0, 1), (1, 0), (1, 3), (1, 6)] i

private def r5 (i : Fin 4) : ZMod 5 × ZMod 5 :=
  ![(0, 1), (0, 2), (1, 0), (2, 0)] i

private def r7 (i : Fin 2) : ZMod 7 × ZMod 7 :=
  ![(0, 1), (1, 0)] i

private abbrev R := ZMod 2 × ZMod 9 × ZMod 5 × ZMod 7

private def columnData (i : CuspLabel) : R × R :=
  let (a, c) := r2 i.1
  let (b, d) := r9 i.2.1
  let (e, f) := r5 i.2.2.1
  let (g, h) := r7 i.2.2.2
  ((a, b, e, g), (c, d, f, h))

/-- The 64 proposed representatives, as columns in the actual residue ring. -/
def cuspRep (i : CuspLabel) : ZMod 630 × ZMod 630 :=
  (crt.symm (columnData i).1, crt.symm (columnData i).2)

/-- Upper-triangular determinant-one action with lower-right entry in `deltaFive`.
The two diagonal entries are written separately to make CRT transparent. -/
def CuspBorelRel (u v : ZMod 630 × ZMod 630) : Prop :=
  ∃ (d e b : ZMod 630), d * e = 1 ∧ reductionFive d ^ 2 = 1 ∧
    e * u.1 + b * u.2 = v.1 ∧ d * u.2 = v.2

theorem cuspBorelRel_iff_units (u v : ZMod 630 × ZMod 630) :
    CuspBorelRel u v ↔ ∃ (d : (ZMod 630)ˣ) (b : ZMod 630), d ∈ deltaFive ∧
      (↑d⁻¹ : ZMod 630) * u.1 + b * u.2 = v.1 ∧ (d : ZMod 630) * u.2 = v.2 := by
  constructor
  · rintro ⟨d, e, b, he, hs, ha, hc⟩
    exact ⟨⟨d, e, he, by simpa only [mul_comm] using he⟩, b, hs, ha, hc⟩
  · rintro ⟨d, b, hs, ha, hc⟩
    exact ⟨d, ↑d⁻¹, b, Units.mul_inv d, hs, ha, hc⟩

private def LocalRel {m : ℕ} (restriction : ZMod m → Prop)
    (u v : ZMod m × ZMod m) : Prop :=
  ∃ (d e b : ZMod m), d * e = 1 ∧ restriction d ∧
    e * u.1 + b * u.2 = v.1 ∧ d * u.2 = v.2

def IsPrimitiveColumn {m : ℕ} (u : ZMod m × ZMod m) : Prop :=
  ∃ x y : ZMod m, x * u.1 + y * u.2 = 1

private def localFrob {m : ℕ} (u : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (121 * u.1, u.2)

private def LocalCertificate {m n : ℕ} (r : Fin n → ZMod m × ZMod m)
    (restriction : ZMod m → Prop) : Prop :=
  (∀ i, IsPrimitiveColumn (r i)) ∧
  (∀ i j, LocalRel restriction (r i) (r j) → i = j) ∧
  (∀ i, LocalRel restriction (r i) (localFrob (r i)))

private instance {m : ℕ} [NeZero m] (P : ZMod m → Prop) [DecidablePred P]
    (x y : ZMod m × ZMod m) : Decidable (LocalRel P x y) :=
  inferInstanceAs (Decidable (∃ (d e b : ZMod m), d * e = 1 ∧ P d ∧
      e * x.1 + b * x.2 = y.1 ∧ d * x.2 = y.2))

private instance {m : ℕ} [NeZero m] (x : ZMod m × ZMod m) :
    Decidable (IsPrimitiveColumn x) :=
  inferInstanceAs (Decidable (∃ u v : ZMod m, u * x.1 + v * x.2 = 1))

private instance {m n : ℕ} [NeZero m] (r : Fin n → ZMod m × ZMod m)
    (P : ZMod m → Prop) [DecidablePred P] : Decidable (LocalCertificate r P) :=
  inferInstanceAs (Decidable ((∀ i, IsPrimitiveColumn (r i)) ∧
    (∀ i j, LocalRel P (r i) (r j) → i = j) ∧
    (∀ i, LocalRel P (r i) (localFrob (r i)))))

private theorem cert2 : LocalCertificate r2 (fun _ => True) := by decide +kernel
private theorem cert9 : LocalCertificate r9 (fun _ => True) := by decide +kernel
private theorem cert5 : LocalCertificate r5 (fun d => d ^ 2 = 1) := by decide +kernel
private theorem cert7 : LocalCertificate r7 (fun _ => True) := by decide +kernel

/-- The label count used in the agreement argument. -/
theorem card_labels : Fintype.card CuspLabel = 64 := by decide +kernel

private theorem cuspBorelRel_iff (u v : ZMod 630 × ZMod 630) :
    CuspBorelRel u v ↔
      LocalRel (fun _ => True) ((crt u.1).1, (crt u.2).1) ((crt v.1).1, (crt v.2).1) ∧
      LocalRel (fun _ => True) ((crt u.1).2.1, (crt u.2).2.1) ((crt v.1).2.1, (crt v.2).2.1) ∧
      LocalRel (fun d => d ^ 2 = 1) ((crt u.1).2.2.1, (crt u.2).2.2.1)
        ((crt v.1).2.2.1, (crt v.2).2.2.1) ∧
      LocalRel (fun _ => True) ((crt u.1).2.2.2, (crt u.2).2.2.2)
        ((crt v.1).2.2.2, (crt v.2).2.2.2) := by
  unfold CuspBorelRel LocalRel reductionFive

  constructor
  · rintro ⟨d, e, b, hde, h5, hab, hc⟩
    have hd := congrArg crt hde
    have ha := congrArg crt hab
    have hc' := congrArg crt hc
    simp only [map_mul, map_add, map_one, Prod.ext_iff] at hd ha hc'
    exact ⟨⟨_, _, _, hd.1, trivial, ha.1, hc'.1⟩,
      ⟨_, _, _, hd.2.1, trivial, ha.2.1, hc'.2.1⟩,
      ⟨_, _, _, hd.2.2.1, h5, ha.2.2.1, hc'.2.2.1⟩,
      ⟨_, _, _, hd.2.2.2, trivial, ha.2.2.2, hc'.2.2.2⟩⟩
  · rintro ⟨⟨d2,e2,b2,h2,_,ha2,hc2⟩, ⟨d9,e9,b9,h9,_,ha9,hc9⟩,
       ⟨d5,e5,b5,h5,hs,ha5,hc5⟩, ⟨d7,e7,b7,h7,_,ha7,hc7⟩⟩
    refine ⟨crt.symm (d2,d9,d5,d7), crt.symm (e2,e9,e5,e7),
      crt.symm (b2,b9,b5,b7), ?_, ?_, ?_, ?_⟩
    · apply crt.injective
      rw [map_mul, map_one, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      exact Prod.ext h2 (Prod.ext h9 (Prod.ext h5 h7))
    · change (crt (crt.symm (d2, d9, d5, d7))).2.2.1 ^ 2 = 1
      rwa [RingEquiv.apply_symm_apply]
    · apply crt.injective
      rw [map_add, map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      exact Prod.ext ha2 (Prod.ext ha9 (Prod.ext ha5 ha7))
    · apply crt.injective
      rw [map_mul, RingEquiv.apply_symm_apply]
      exact Prod.ext hc2 (Prod.ext hc9 (Prod.ext hc5 hc7))

/-- No two of the displayed columns belong to the same orbit. -/
theorem cuspRep_separated {i j : CuspLabel} (h : CuspBorelRel (cuspRep i) (cuspRep j)) :
    i = j := by
  have hh := (cuspBorelRel_iff _ _).1 h
  simp only [cuspRep, RingEquiv.apply_symm_apply] at hh
  exact Prod.ext (cert2.2.1 _ _ hh.1) <|
    Prod.ext (cert9.2.1 _ _ hh.2.1) <|
      Prod.ext (cert5.2.1 _ _ hh.2.2.1) (cert7.2.1 _ _ hh.2.2.2)

/-- Cyclotomic multiplication by 121 fixes each displayed orbit. -/
theorem cuspRep_frobenius (i : CuspLabel) :
    CuspBorelRel (cuspRep i) (121 * (cuspRep i).1, (cuspRep i).2) := by
  apply (cuspBorelRel_iff _ _).2
  simp only [cuspRep, map_mul, map_ofNat, RingEquiv.apply_symm_apply]
  exact ⟨cert2.2.2 _, cert9.2.2 _, cert5.2.2 _, cert7.2.2 _⟩

/-- Each column is primitive. Its entries generate the unit ideal in the residue ring. -/
theorem cuspRep_primitive (i : CuspLabel) : IsPrimitiveColumn (cuspRep i) := by
  obtain ⟨x2, y2, h2⟩ := cert2.1 i.1
  obtain ⟨x9, y9, h9⟩ := cert9.1 i.2.1
  obtain ⟨x5, y5, h5⟩ := cert5.1 i.2.2.1
  obtain ⟨x7, y7, h7⟩ := cert7.1 i.2.2.2
  refine ⟨crt.symm (x2,x9,x5,x7), crt.symm (y2,y9,y5,y7), crt.injective ?_⟩
  simp only [cuspRep, map_mul, map_add, map_one, RingEquiv.apply_symm_apply]
  exact Prod.ext h2 (Prod.ext h9 (Prod.ext h5 h7))

#print axioms deltaFive_index
#print axioms cuspBorelRel_iff_units
#print axioms neg_one_mem_deltaFive
#print axioms card_labels
#print axioms cuspRep_separated
#print axioms cuspRep_frobenius
#print axioms cuspRep_primitive

end Paper60.ExceptionalCusps
