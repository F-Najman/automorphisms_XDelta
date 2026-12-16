import CheckEightTrivial
import CheckDeltaAdjusted
import Paper60.CharacterHeckeWork.ConductorLocal.Result

/-! # Computing the conductor of a character and its powers from the kernel

A character factors through d exactly when its kernel contains every unit
congruent to one modulo d. This tests that condition on the subgroup masks
already checked for the genus calculation.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Kernel
open Paper60.IndependentWork.GenusEnumeration
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.EvenCharacterTypes
open SectionSeven FullScanWork FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup TauCeti
open scoped Classical
variable {N : ℕ} [NeZero N] {m : ℕ}

def factors (n m r d : ℕ) : Bool :=
  (unitsL n).all fun x => x % d != 1 % d || m.testBit (x ^ r % n)

def conductor (n m r : ℕ) : ℕ :=
  ((List.range' 1 n).filter (fun d => n % d == 0 && factors n m r d)).foldr Nat.gcd 0

omit [NeZero N] in
theorem mem_units {x : ℕ} : x ∈ unitsL N ↔ x < N ∧ x.Coprime N := by
  simp [unitsL, Nat.Coprime, Nat.gcd_comm]

theorem factors_iff (hv : validB N m = true) (χ : (ZMod N)ˣ →* ℂˣ)
    (hk : χ.ker = maskSub m hv) {d : ℕ} (hd : d ∣ N) (r : ℕ) :
    factors N m r d = true ↔ (DirichletCharacter.conductor (MulChar.ofUnitHom (χ ^ r))) ∣ d := by
  rw [← DirichletCharacter.mem_conductorSet_iff_conductor_dvd _ hd,
    DirichletCharacter.mem_conductorSet_iff, DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  have red (u : (ZMod N)ˣ) : u ∈ (ZMod.unitsMap hd).ker ↔ (u : ZMod N).val % d = 1 % d := by
    rw [MonoidHom.mem_ker, ← Units.val_eq_one, ZMod.unitsMap_val, ZMod.cast_eq_val,
      ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  have image (u : (ZMod N)ˣ) : u ∈ (MulChar.ofUnitHom (χ ^ r)).toUnitHom.ker ↔
      m.testBit ((u : ZMod N).val ^ r % N) = true := by
    have eq : (MulChar.ofUnitHom (χ ^ r)).toUnitHom = χ ^ r := by
      ext v
      simp
    rw [eq, MonoidHom.mem_ker, MonoidHom.pow_apply, ← map_pow, ← MonoidHom.mem_ker,
      hk, mem_maskSub, Units.val_pow_eq_pow_val, show ((u : ZMod N) ^ r).val = (u : ZMod N).val ^ r % N by
        conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod N), ← Nat.cast_pow, ZMod.val_natCast]]
  simp only [factors, List.all_eq_true, mem_units, Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro h u hu
    exact (image u).mpr ((h _ ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩).resolve_left
      (not_not.mpr ((red u).mp hu)))
  · intro h x hx
    refine or_iff_not_imp_left.mpr fun e => ?_
    let u := ZMod.unitOfCoprime x hx.2
    have hu : (u : ZMod N).val = x := by
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hx.1]
    rw [← hu]
    exact (image u).mp (h ((red u).mpr (hu ▸ by exact not_not.mp e)))

theorem dvd_fold (l : List ℕ) (d : ℕ) :
    d ∣ l.foldr Nat.gcd 0 ↔ ∀ x ∈ l, d ∣ x := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Nat.dvd_gcd_iff, ih]

theorem conductor_eq (hv : validB N m = true) (χ : (ZMod N)ˣ →* ℂˣ)
    (hk : χ.ker = maskSub m hv) (r : ℕ) :
    conductor N m r = (DirichletCharacter.conductor (MulChar.ofUnitHom (χ ^ r))) := by
  let d := (DirichletCharacter.conductor (MulChar.ofUnitHom (χ ^ r)))
  let l := (List.range' 1 N).filter (fun a => N % a == 0 && factors N m r a)
  have he (x : ℕ) : x ∈ l ↔ x ∣ N ∧ d ∣ x := by
    simp only [l, List.mem_filter, List.mem_range'_1, Bool.and_eq_true, beq_iff_eq,
      ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · exact fun h => ⟨h.2.1, (factors_iff hv χ hk h.2.1 r).mp h.2.2⟩
    · rintro ⟨h, hd⟩
      have := Nat.le_of_dvd (NeZero.pos N) h
      have := Nat.pos_of_dvd_of_pos h (NeZero.pos N)
      exact ⟨by omega, h, (factors_iff hv χ hk h r).mpr hd⟩
  have hd : d ∈ l := (he d).mpr ⟨DirichletCharacter.conductor_dvd_level _, dvd_refl _⟩
  refine Nat.dvd_antisymm ?_ ((dvd_fold l d).mpr fun x hx => ((he x).mp hx).2)
  exact (dvd_fold l _).mp (dvd_refl _) d hd

#print axioms conductor_eq
end Paper60.OggPort.Scan.Kernel
