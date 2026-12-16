import CheckPacketCMBasis
import CheckArithmeticTateGenusRank
import CheckFourierForget
import CheckScanTrivialScore

/-! # The multiplicity of the trivial nebentypus at primitive level 108 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace Paper60.OggPort.Trivial
open AlgebraicCurve ModularCurve Paper60.OggHecke
open SectionSeven CMBridgeWork.DimensionBridge IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2 Paper60.Hecke
open scoped Classical TensorProduct
noncomputable section

variable {N : ℕ} [NeZero N]

theorem compatible_count (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    Nat.card (compatibleIndices Δ) = Analytic.genus (gammaDelta N Δ) := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (N + 1)
  have : Fact p.Prime := ⟨hpr⟩
  have hpN : ¬ p ∣ N := fun h => (by omega : N < p).not_ge (Nat.le_of_dvd (NeZero.pos N) h)
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)
  obtain ⟨P,hP⟩ := exists_packets_common_embedding Δ τ
  obtain ⟨e, _, _⟩ := exists_classicalIndex_equiv P hpN τ hP
  rw [← Nat.card_congr e, card_all_copies P hpN]
  let C := CuspForm (CohCarrier.GammaH N Δ) 2
  obtain ⟨n, _, eC, eT, _, _⟩ := exists_integral_goodOperator_matrices N Δ ∅ p (PadicAlgCl p)
  have hc := eC.finrank_eq
  have ht := eT.finrank_eq
  have hfin : Module.Finite ℂ C := Module.Finite.equiv (DiamondCompare.identify N Δ).symm
  rw [Module.finrank_prod, Module.finrank_pi, (DiamondCompare.identify N Δ).finrank_eq] at hc
  rw [finrank_arithmeticJacobianTate_eq_twice_analyticGenus, Module.finrank_pi] at ht
  omega

theorem compatible_top_count (N : ℕ) [NeZero N] :
    Nat.card (compatibleIndices (⊤ : Subgroup (ZMod N)ˣ)) = Analytic.genus (Gamma0 N) := by
  have he : Analytic.genus (gammaDelta N (⊤ : Subgroup (ZMod N)ˣ)) = Analytic.genus (Gamma0 N) := by
    congr 1
    exact gammaDelta_top_eq _
  exact (compatible_count N ⊤).trans he

def newCount (m : ℕ) : ℕ :=
  if hm : 0 < m then have : NeZero m := ⟨hm.ne'⟩; Nat.card {g : Newform m 2 // g.χ = 1} else 0

theorem newCount_eq (m : ℕ+) : Nat.card {g : Newform m 2 // g.χ = 1} = newCount m := by
  rw [newCount]
  split
  · rfl
  · rename_i h; exact (h m.property).elim

theorem trivial_iff {m : ℕ+} (g : Newform m 2) (hm : (m : ℕ) ∣ N) :
    Induces g hm 1 ↔ g.χ = 1 := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro u
    obtain ⟨v,rfl⟩ := ZMod.unitsMap_surjective hm u
    exact DFunLike.congr_fun h v
  · intro h
    rw [CMBridgeWork.DimensionBridge.Induces,h]
    rfl

theorem compatible_top_iff (x : LRIndex N 2) : x ∈ compatibleIndices (⊤ : Subgroup (ZMod N)ˣ) ↔ x.2.χ = 1 := by
  rw [← trivial_iff x.2 (dvd_of_mul_left_dvd x.1.property)]
  constructor
  · rintro ⟨χ,hχ⟩
    have he : χ.val = 1 := MonoidHom.ext fun u =>
      (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ (⊤ : Subgroup (ZMod N)ˣ) χ.val).mp χ.property u trivial
    rwa [← he]
  · intro hx
    exact ⟨1,hx⟩

private def topEquiv (N : ℕ) [NeZero N] :
    compatibleIndices (⊤ : Subgroup (ZMod N)ˣ) ≃ Σ p : {p : ℕ+ × ℕ+ // (p.2 : ℕ) * p.1 ∣ N},
      {g : Newform p.val.1 2 // g.χ = 1} where
  toFun x := ⟨x.1.1, ⟨x.1.2, (compatible_top_iff _).mp x.2⟩⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, (compatible_top_iff _).mpr y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem newCount_sum (N : ℕ) [NeZero N] :
    (∑ m ∈ N.divisors, (N / m).divisors.card * newCount m) = Analytic.genus (Gamma0 N) := by
  rw [← compatible_top_count, Nat.card_congr (topEquiv N), Nat.card_sigma]
  simp_rw [newCount_eq]
  have h := sum_pnatMulDvd_eq_sum_card_divisors_smul (N := N) (fun m => newCount m)
  simp only [smul_eq_mul] at h
  rw [h, ← Finset.sum_coe_sort _ _]
  exact (Fintype.sum_equiv (pnatDvdEquivDivisors N).symm _ _ fun i => rfl)

#print axioms newCount_sum

open FullScanSpec FullScanWork.Genus69

/-- Only one level-108 primitive form has trivial nebentypus. -/
theorem newCount108 : newCount 108 = 1 := by
  have h12 := newCount_sum 12
  have g12 := twelve_genus 12
  rw [show threshold12 12 = -12 by decide +kernel] at g12
  rw [show (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} by decide +kernel] at h12
  have h18 := newCount_sum 18
  have g18 := twelve_genus 18
  rw [show threshold12 18 = -12 by decide +kernel] at g18
  rw [show (18 : ℕ).divisors = {1, 2, 3, 6, 9, 18} by decide +kernel] at h18
  have h27 := newCount_sum 27
  have g27 := twelve_genus 27
  rw [show threshold12 27 = 0 by decide +kernel] at g27
  rw [show (27 : ℕ).divisors = {1, 3, 9, 27} by decide +kernel] at h27
  have h36 := newCount_sum 36
  have g36 := twelve_genus 36
  rw [show threshold12 36 = 0 by decide +kernel] at g36
  rw [show (36 : ℕ).divisors = {1, 2, 3, 4, 6, 9, 12, 18, 36} by decide +kernel] at h36
  have h54 := newCount_sum 54
  have g54 := twelve_genus 54
  rw [show threshold12 54 = 36 by decide +kernel] at g54
  rw [show (54 : ℕ).divisors = {1, 2, 3, 6, 9, 18, 27, 54} by decide +kernel] at h54
  have h108 := newCount_sum 108
  have g108 := twelve_genus 108
  rw [show threshold12 108 = 108 by decide +kernel] at g108
  rw [show (108 : ℕ).divisors = {1, 2, 3, 4, 6, 9, 12, 18, 27, 36, 54, 108} by decide +kernel] at h108
  norm_num [Finset.sum_insert,
    show (1 : ℕ).divisors.card = 1 by decide +kernel,
    show (2 : ℕ).divisors.card = 2 by decide +kernel,
    show (3 : ℕ).divisors.card = 2 by decide +kernel,
    show (4 : ℕ).divisors.card = 3 by decide +kernel,
    show (6 : ℕ).divisors.card = 4 by decide +kernel,
    show (9 : ℕ).divisors.card = 3 by decide +kernel,
    show (12 : ℕ).divisors.card = 6 by decide +kernel,
    show (18 : ℕ).divisors.card = 6 by decide +kernel,
    show (27 : ℕ).divisors.card = 4 by decide +kernel,
    show (36 : ℕ).divisors.card = 9 by decide +kernel,
    show (54 : ℕ).divisors.card = 8 by decide +kernel,
    show (108 : ℕ).divisors.card = 12 by decide +kernel] at h12 h18 h27 h36 h54 h108
  omega

#print axioms compatible_count
#print axioms newCount108

end
end Paper60.OggPort.Trivial
