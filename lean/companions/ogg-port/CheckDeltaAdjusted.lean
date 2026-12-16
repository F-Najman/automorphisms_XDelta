import CheckDeltaUnits
import CheckDeltaWeight

/-! # A computable CM bound with the extra-unit correction

We work one discriminant at a time, before adding the old copies for all
characters trivial on Δ. All estimates are on the actual cusp spaces.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open CMBridgeWork CMBridgeWork.DimensionBridge SectionSeven FullScanSpec FullScanWork
open FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Check69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup
open scoped Classical

variable {N : ℕ} [NeZero N] {D : ℕ} {fs : List (ℕ × ℕ)}

def evalTerm (fs : List (ℕ × ℕ)) (cs : List ℕ) (D : ℕ) : ℤ :=
  (ClassFast.hcl D : ℤ) * (List.zipWith (fun pe c => lwF pe.1 pe.2 D c false) fs cs).prod

def unitTerm (fs : List (ℕ × ℕ)) (cs : List ℕ) (D : ℕ) : ℤ :=
  if D = 3 ∨ D = 4 then evalTerm fs cs D / 2 else evalTerm fs cs D

def unitScore (n : ℕ) (fs : List (ℕ × ℕ)) (cs : List ℕ) : ℤ :=
  ((discGen n fs).map (unitTerm fs cs)).sum

theorem evalTerm_eq (χ : (ZMod N)ˣ →* ℂˣ) (hn : N ≤ 10^7)
    (h : FacOK N fs) (hD : D ∈ discSet N) :
    (classNum D : ℤ) * ∏ p ∈ N.primeFactors, EFactor N D χ p =
      evalTerm fs (typesOf fs χ) D := by
  obtain ⟨⟨hd, _⟩, hf⟩ := mem_discSet.mp hD
  have hd₃ : 3 ≤ D := by
    have := hf.1
    have := Nat.pos_of_dvd_of_pos hd h.pos
    omega
  let c := EvenCharacterTypes.code N χ
  have he (p : ℕ) (hp : p ∈ N.primeFactors) :
      EFactor N D χ p = localWeighted p (N.factorization p) D (c p) false := by
    rw [← BridgeAssembly.discSet_EC] at hD
    rw [← BridgeAssembly.EFactor_EC, EvenCharacterTypes.EFactor,
      EvenCharacterTypes.condExp_eq_sExp ConductorLocal.result N D χ hp,
      EpsLocalId.sExp_eq' N χ hD hp]
    exact EvenCharacterTypes.sum_eq_localWeighted (Nat.prime_of_mem_primeFactors hp) hf _ (c p)
  rw [classNum, ClassFast.primitive_card_eq_hcl D hd₃ ((Nat.le_of_dvd h.pos hd).trans hn) hf,
    Finset.prod_congr rfl he, fac_prod h (fun p e => localWeighted p e D (c p) false),
    evalTerm, typesOf, zipWith_map_self]
  congr 2
  exact List.map_congr_left fun pe hpe => lwF_eq (h.prime pe hpe) _ _ _ _

theorem unitTerm_bound (χ : (ZMod N)ˣ →* ℂˣ) (he : IsEvenChar χ) (hn : N ≤ 10^7)
    (h : FacOK N fs) (hD : D ∈ discSet N) :
    (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) ≤ unitTerm fs (typesOf fs χ) D := by
  obtain ⟨⟨hd, _⟩, hf⟩ := mem_discSet.mp hD
  unfold unitTerm
  rw [← evalTerm_eq χ hn h hD]
  split
  · rename_i hex
    have := twice_by χ hex hf hd
    omega
  · exact finrank_cmSubspaceBy_le Ribet.count he hf hd

theorem finrank_le_unitScore (χ : (ZMod N)ˣ →* ℂˣ) (he : IsEvenChar χ) (hn : N ≤ 10^7)
    (h : FacOK N fs) (hnd : (discGen N fs).Nodup) :
    (Module.finrank ℂ (cmSubspace N χ) : ℤ) ≤ unitScore N fs (typesOf fs χ) := by
  have hd : discSet N = (discGen N fs).toFinset := by
    ext D
    rw [mem_discSet, List.mem_toFinset, ← disc_mem h, Nat.mem_divisors]
  rw [unitScore, ← List.sum_toFinset _ hnd, ← hd, finrank_cmSubspace]
  calc
    _ ≤ ∑ D ∈ discSet N, (Nat.card (cmIndexBy N χ D) : ℤ) := by
      exact_mod_cast card_cmIndex_le Ribet.count (N := N) (χ := χ) he
    _ ≤ _ := Finset.sum_le_sum fun D hD => by
      have ha := unitTerm_bound χ he hn h hD
      rw [cmSubspaceBy, finrank_span_lrForm_image] at ha
      exact ha

noncomputable def cmWeight (χ : (ZMod N)ˣ →* ℂˣ) : ℤ :=
  24 * (Module.finrank ℂ (cmSubspace N χ) : ℤ) - threshold12 N

theorem cm_of_weight (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hn : 200 < N) (h : ∑ χ : deltaCharacters Δ, cmWeight χ.val < 0) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  have hcard : Fintype.card (deltaCharacters Δ) = Δ.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index]
    exact CommGroup.card_subgroupOrderIsoSubgroupMonoidHom ℂ Δ
  have hg := two_le_genus_gamma0_of_gt_200 N hn
  have hl := genus_gammaDelta_ge_index N Δ hs (by omega)
  have he : (Δ.index : ℤ) * ((Analytic.genus (Gamma0 N) : ℤ) - 1) + 1 ≤
      Analytic.genus (gammaDelta N Δ) := by
    have hh := Int.ofNat_le.mpr hl
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ Analytic.genus (Gamma0 N) by omega),
      Nat.cast_one] using hh
  simp only [cmWeight, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard, ← Nat.cast_sum] at h
  have hgen : threshold12 N = 12 * ((Analytic.genus (Gamma0 N) : ℤ) - 1) := by
    have := Genus69.twelve_genus N
    omega
  rw [hgen, ← dimension_sum Δ] at h
  zify
  linarith only [h, he]

def unitCheck (n : ℕ) (fs : List (ℕ × ℕ)) (cap : List ℕ → ℤ) : Prop :=
  n ≤ 10^7 ∧ facB n fs = true ∧ (discGen n fs).Nodup ∧
  ∀ cs ∈ allSels fs, selEven fs cs = true → 24 * unitScore n fs cs - thrF n fs ≤ cap cs

instance (n : ℕ) (fs : List (ℕ × ℕ)) (cap : List ℕ → ℤ) : Decidable (unitCheck n fs cap) := by
  unfold unitCheck
  infer_instance

theorem cmWeight_le {cap : List ℕ → ℤ} (hc : unitCheck N fs cap)
    (χ : (ZMod N)ˣ →* ℂˣ) (he : IsEvenChar χ) : cmWeight χ ≤ cap (typesOf fs χ) := by
  obtain ⟨hn, hF, hnd, hall⟩ := hc
  have hf := facB_sound hF
  let c := EvenCharacterTypes.code N χ
  have hsel := (evenSel_iff hf c).mp (EvenCharacterTypes.evenSelection_code N χ he)
  have hmem := map_mem_allSels (fun pe => c pe.1) fs (by
    have := hsel.1
    unfold typesOK at this
    rw [zipWith_map_self] at this
    simpa using this)
  rw [cmWeight, thr_eq hf]
  have hb := finrank_le_unitScore χ he hn hf hnd
  refine le_trans ?_ (hall _ hmem hsel.2)
  change 24 * (Module.finrank ℂ (cmSubspace N χ) : ℤ) - thrF N fs ≤
    24 * unitScore N fs (typesOf fs χ) - thrF N fs
  omega

theorem cm_of_unitCheck (hc : unitCheck N fs weakCap)
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  apply cm_of_weight Δ hs hn
  have hb (χ : deltaCharacters Δ) : cmWeight χ.val ≤ weakCap (typesOf fs χ.val) := by
    have he := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
    exact cmWeight_le hc χ.val (he _ hs)
  apply Finset.sum_neg' (fun χ _ => (hb χ).trans (by unfold weakCap; split <;> decide))
  exact ⟨1, Finset.mem_univ _, lt_of_le_of_lt (hb 1) (by
    change weakCap (typesOf fs (1 : (ZMod N)ˣ →* ℂˣ)) < 0
    rw [typesOf_one]
    simp [weakCap])⟩

#print axioms evalTerm_eq
#print axioms finrank_le_unitScore
#print axioms cm_of_weight
#print axioms cmWeight_le
#print axioms cm_of_unitCheck

end Paper60.OggPort.Scan
