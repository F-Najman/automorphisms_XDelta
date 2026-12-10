import Paper60.Level63SexticPackedData
import Paper60.IntegerPolynomialPacking

/-! Decoding the integer calculation of the sextic substitutions. The two
variables occupy different places in the integer representation. -/

namespace Paper60.Level63.QuotientPencil.Tower

open Polynomial IntegerPolynomialPacking CanonicalGenerators CanonicalOrbit
open scoped Polynomial

noncomputable def zFormalDifference (g i : Fin 2) : Element ℤ[X][X] :=
  mapDifference (Polynomial.C Polynomial.X) Polynomial.X g i

noncomputable def octicZ : ℤ[X][X] := octic.map Polynomial.C

def RemainderBounds (r : ℤ[X][X]) : Prop :=
  ∀ k : ℕ, (r.coeff k).natDegree ≤ 75 ∧
    ∀ n : ℕ, ((r.coeff k).coeff n).natAbs < packingBase.natAbs

/-- Bounds on the signed integer digits after monic reduction in the root. -/
def PackedRemainderBounds (g i : Fin 2) : Prop :=
  ∀ j : Fin 3,
    RemainderBounds ((zFormalDifference g i j).1 %ₘ octicZ) ∧
      RemainderBounds ((zFormalDifference g i j).2 %ₘ octicZ)

theorem octic_monic : octic.Monic := by unfold octic; monicity!

theorem octic_natDegree : octic.natDegree = 8 := by unfold octic; compute_degree!

theorem octicZ_monic : octicZ.Monic := octic_monic.map _

theorem octicZ_natDegree : octicZ.natDegree = 8 := by
  rw [octicZ, octic_monic.natDegree_map, octic_natDegree]

private theorem octicZ_ne_one : octicZ ≠ 1 := by
  intro h
  have h' := congrArg natDegree h
  simp [octicZ_natDegree] at h'

private theorem eval_octic {K : Type*} [CommRing K] (z : K) :
    Polynomial.eval₂RingHom (Int.castRingHom K) z octic =
      z^8 - 3*z^7 + 4*z^6 - 3*z^5 + 3*z^4 - 3*z^3 + 4*z^2 - 3*z + 1 := by
  simp only [octic, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

private noncomputable def partialEval : ℤ[X] →+* ℤ :=
  Polynomial.evalRingHom packingBase

private noncomputable def packedEval : ℤ[X][X] →+* ℤ :=
  Polynomial.eval₂RingHom partialEval packedRoot

private theorem packedEval_eq (p : ℤ[X][X]) :
    packedEval p = (p.map partialEval).eval packedRoot := by
  simp [packedEval, eval_map]

private theorem packedEval_octicZ : packedEval octicZ = integerOctic packedRoot := by
  have hf : partialEval.comp Polynomial.C = Int.castRingHom ℤ := Subsingleton.elim _ _
  change (octic.map Polynomial.C).eval₂ partialEval packedRoot = _
  rw [eval₂_map, hf]
  exact eval_octic (K := ℤ) packedRoot

set_option maxRecDepth 10000 in
private theorem bound_constants :
    76 ≤ packingBase.natAbs ∧ 1 ≤ packedRoot.natAbs ∧
    packingBase.natAbs^77 < packedRoot.natAbs ∧
    8 * (packingBase.natAbs^77 * packedRoot.natAbs^7) < (integerOctic packedRoot).natAbs := by
  decide +kernel

private theorem packed_dvd_of_bounds (p : ℤ[X][X])
    (hb : RemainderBounds (p %ₘ octicZ)) (hd : integerOctic packedRoot ∣ packedEval p) :
    octicZ ∣ p := by
  let r := p %ₘ octicZ
  have hbase : packingBase ≠ 0 := by decide
  have hroot : packedRoot ≠ 0 := pow_ne_zero _ hbase
  have hrdeg : r.natDegree ≤ 7 := by
    have h := natDegree_modByMonic_lt p octicZ_monic octicZ_ne_one
    rw [octicZ_natDegree] at h
    exact Nat.le_of_lt_succ h
  have hmod : r.map partialEval = p.map partialEval %ₘ octicZ.map partialEval :=
    map_modByMonic partialEval octicZ_monic
  have hc k : ((r.map partialEval).coeff k).natAbs ≤ packingBase.natAbs^77 := by
    rw [coeff_map]
    change ((r.coeff k).eval packingBase).natAbs ≤ _
    have hh := natAbs_eval_le (base := packingBase) (d := 75) (c := packingBase.natAbs)
      (by have := bound_constants.1; omega) (hb k).1 (fun n ↦ (hb k).2 n |>.le)
    refine hh.trans ?_
    rw [← pow_succ', pow_succ' _ 76]
    exact Nat.mul_le_mul_right _ bound_constants.1
  have hvalu : ((r.map partialEval).eval packedRoot).natAbs < (integerOctic packedRoot).natAbs :=
    (natAbs_eval_le bound_constants.2.1 (natDegree_map_le.trans hrdeg) hc).trans_lt
      bound_constants.2.2.2
  have he : (r.map partialEval).eval packedRoot = 0 := by
    rw [hmod] at hvalu ⊢
    have hh := packedEval_octicZ
    rw [packedEval_eq] at hh
    apply eval_remainder_eq_zero_of_dvd
    · rwa [hh, ← packedEval_eq]
    · rwa [hh]
  have hr0 : r.map partialEval = 0 :=
    eq_zero_of_eval_eq_zero hroot (fun k ↦ (hc k).trans_lt bound_constants.2.2.1) he
  have hz : r = 0 := by
    apply Polynomial.ext
    intro k
    have hj := congrArg (fun p : ℤ[X] ↦ p.coeff k) hr0
    simp only [coeff_map, coeff_zero] at hj ⊢
    exact eq_zero_of_eval_eq_zero hbase (hb k).2 hj
  exact (modByMonic_eq_zero_iff_dvd octicZ_monic).mp hz

/-- Recover the four exact polynomial divisibility tests from the checked integer
congruences and the coefficient bounds. -/
theorem packed_divisibility (g i : Fin 2) (hb : PackedRemainderBounds g i) (j : Fin 3) :
    octicZ ∣ (zFormalDifference g i j).1 ∧ octicZ ∣ (zFormalDifference g i j).2 := by
  have hh := packed_checks g i j
  have hm : map6 packedEval (zFormalDifference g i) = mapDifference packingBase packedRoot g i := by
    simp [zFormalDifference, map_mapDifference, packedEval, partialEval]
  have hj := congrArg (fun p : Element ℤ ↦ p j) hm
  have hfst := congrArg Prod.fst hj
  have hsnd := congrArg Prod.snd hj
  change packedEval (zFormalDifference g i j).1 = (mapDifference packingBase packedRoot g i j).1 at hfst
  change packedEval (zFormalDifference g i j).2 = (mapDifference packingBase packedRoot g i j).2 at hsnd
  exact ⟨packed_dvd_of_bounds _ (hb j).1 (Int.dvd_of_emod_eq_zero (by
    change packedEval (zFormalDifference g i j).1 % integerOctic packedRoot = 0
    rw [hfst]
    exact hh.1)),
    packed_dvd_of_bounds _ (hb j).2 (Int.dvd_of_emod_eq_zero (by
      change packedEval (zFormalDifference g i j).2 % integerOctic packedRoot = 0
      rw [hsnd]
      exact hh.2))⟩

/-- Evaluating the unpacked coefficient identity in any field containing a
root of the octic recovers the six zero chart coordinates. -/
theorem difference_zero_of_packed_bounds {K : Type*} [Field K]
    (a z : K) (hz : rootEquation z) (g i : Fin 2) (hb : PackedRemainderBounds g i) :
    mapDifference a z g i = 0 := by
  let e := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom K) a) z
  have ho : e octicZ = 0 := by
    change (octic.map Polynomial.C).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) a) z = 0
    rw [eval₂_map]
    have hf : (Polynomial.eval₂RingHom (Int.castRingHom K) a).comp Polynomial.C =
        Int.castRingHom K := Subsingleton.elim _ _
    rw [hf]
    exact (eval_octic z).trans hz
  have h : map6 e (zFormalDifference g i) = 0 := by
    ext j
    · obtain ⟨q, hq⟩ := (packed_divisibility g i hb j).1
      change e (zFormalDifference g i j).1 = 0
      rw [hq, map_mul, ho, zero_mul]
    · obtain ⟨q, hq⟩ := (packed_divisibility g i hb j).2
      change e (zFormalDifference g i j).2 = 0
      rw [hq, map_mul, ho, zero_mul]
  simpa [zFormalDifference, map_mapDifference, e] using h

end Paper60.Level63.QuotientPencil.Tower
