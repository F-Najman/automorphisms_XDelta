import CheckEightSharper
import CheckEightCode
import Paper60.IndependentWork.GenusEnumeration.Result

/-! # The old contribution from level 48 at levels 96 and 192

The even character of conductor 12 has at most two primitive forms
at level 48, by the genus of the double cover of X₀(48). Each occurs
twice at level 96 and three times at level 192.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open CMBridgeWork CMBridgeWork.DimensionBridge SectionSeven FullScanSpec FullScanWork
open FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Check69
open CharacterHeckeWork CongruenceSubgroup IndependentWork.GenusEnumeration
open TauCeti HeckeRing.GL2

private theorem mask48 : validB 48 140909329000450 = true := by decide +kernel

private theorem actual48 (φ : (ZMod 48)ˣ →* ℂˣ) (hne : φ ≠ 1)
    (hφ : maskSub _ mask48 ≤ φ.ker) : Module.finrank ℂ (actualSpace 48 φ) ≤ 2 := by
  classical
  let Δ := maskSub _ mask48
  let c : deltaCharacters Δ :=
    ⟨φ, (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ φ).mpr
      (fun x hx => MonoidHom.mem_ker.mp (hφ hx))⟩
  have hc : c ≠ 1 := fun e => hne (congrArg Subtype.val e)
  let f (a : deltaCharacters Δ) := Module.finrank ℂ (actualSpace 48 a.val)
  have he : ∑ a ∈ ({c,1} : Finset _), f a = f c + f 1 := by simp [hc]
  have hb : Module.finrank ℂ (actualSpace 48 φ) + Analytic.genus (Gamma0 48) ≤
      Analytic.genus (gammaDelta 48 Δ) := by
    rw [genus_sum, ← actual_one]
    change f c + f 1 ≤ _
    rw [← he]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hg := Genus69.twelve_genus 48
  rw [show threshold12 48 = 24 by decide +kernel] at hg
  have h := twelve_mul_genus_maskSub _ mask48
  rw [show e2B 48 140909329000450 = 0 by decide +kernel,
      show e3B 48 140909329000450 = 0 by decide +kernel,
      show 6 * cuspB 48 140909329000450 (sizeB 48 140909329000450) = 144 by decide +kernel,
      show 12 + psiB 48 * (Nat.totient 48 / sizeB 48 140909329000450) = 204 by decide +kernel] at h
  change 12 * Analytic.genus (gammaDelta 48 Δ) + 3 * (0 * _) + 4 * (0 * _) + 144 = 204 at h
  simp only [zero_mul, mul_zero] at h
  omega

variable {N v k r : ℕ} [NeZero N] (hN : (N = 96 ∧ v = 5 ∧ k = 4 ∧ r = 2) ∨
    (N = 192 ∧ v = 6 ∧ k = 9 ∧ r = 3)) (χ : (ZMod N)ˣ →* ℂˣ)
  (he : IsEvenChar χ) (ht : typesOf [(2,v),(3,1)] χ = [1,3])

local macro "levels48 " h:ident : tactic =>
  `(tactic| rcases ($h:ident) with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;> subst_vars <;> decide +kernel)

section
include hN

include ht in
private theorem cond12 : DirichletCharacter.conductor (MulChar.ofUnitHom χ) ∣ 12 := by
  have ha := code_of_conductors χ (p := 2) (by levels48 hN)
  simp only [typesOf, List.map_cons, List.map_nil, List.cons.injEq] at ht
  simp only [ite_true, ht.1] at ha
  have hd := DirichletCharacter.conductor_dvd_level (MulChar.ofUnitHom χ)
  have hcheck : ∀ d ∈ Nat.divisors N, Nat.factorization d 2 ≤ 2 → d ∣ 12 := by levels48 hN
  exact hcheck _ (Nat.mem_divisors.mpr ⟨hd,NeZero.ne _⟩) (by omega)

include ht he in
private theorem primitive48 : cmCount N χ 3 48 ≤ 2 := by
  have hc := cond12 hN χ ht
  have hf : DirichletCharacter.FactorsThrough (MulChar.ofUnitHom χ) 12 := by
    rw [← DirichletCharacter.mem_conductorSet_iff,
      DirichletCharacter.mem_conductorSet_iff_conductor_dvd _ (show 12 ∣ N by levels48 hN)]
    exact hc
  let η := hf.χ₀.toUnitHom
  let φ := η.comp (ZMod.unitsMap (show 12 ∣ 48 by decide))
  have hl : η.comp (ZMod.unitsMap hf.dvd) = χ := by
    have hh := congrArg MulChar.toUnitHom hf.eq_changeLevel
    rw [DirichletCharacter.changeLevel_toUnitHom] at hh
    exact hh.symm.trans (by ext x; simp)
  have hχ : φ.comp (ZMod.unitsMap (show 48 ∣ N by levels48 hN)) = χ := by
    unfold φ
    rw [MonoidHom.comp_assoc, ZMod.unitsMap_comp]
    exact hl
  have hn : φ ≠ 1 := by
    intro h
    rw [h, MonoidHom.one_comp] at hχ
    rw [← hχ, typesOf_one] at ht
    simp at ht
  have hh : η (-1) = 1 := by
    change χ (-1) = 1 at he
    rw [← hl, MonoidHom.comp_apply, ZMod.unitsMap_neg, map_one] at he
    exact he
  have hk : maskSub _ mask48 ≤ φ.ker := by
    intro x hx
    have hs : ∀ x : (ZMod 48)ˣ, (140909329000450 : ℕ).testBit (x : ZMod 48).val = true →
        ZMod.unitsMap (show 12 ∣ 48 by decide) x = 1 ∨
        ZMod.unitsMap (show 12 ∣ 48 by decide) x = -1 := by decide +kernel
    change η (ZMod.unitsMap _ x) = 1
    rcases hs x (mem_maskSub.mp hx) with h | h
    · rw [h, map_one]
    · rw [h, hh]
  have hb := actual48 φ hn hk
  rw [finrank_actual_eq] at hb
  let M : {M : ℕ+ // (M : ℕ) ∣ N} := ⟨48, by levels48 hN⟩
  change cmCount N χ 3 M.val ≤ 2
  rw [cmCount_eq]
  apply le_trans _ hb
  refine Nat.card_le_card_of_injective (fun g =>
    ⟨⟨⟨(48,1), by decide⟩, g.val⟩, ?_⟩) ?_
  · have hg : g.val.χ.comp (ZMod.unitsMap M.property) = χ := g.property.1
    change g.val.χ.comp (ZMod.unitsMap (dvd_refl 48)) = φ
    erw [ZMod.unitsMap_self, MonoidHom.comp_id]
    ext x
    obtain ⟨y,rfl⟩ := ZMod.unitsMap_surjective M.property x
    exact congrArg Units.val (DFunLike.congr_fun (hg.trans hχ.symm) y)
  · intro a b hab
    exact Subtype.ext (Sigma.mk.inj (congrArg Subtype.val hab)).2.eq

private theorem hdisc3 : 3 ∈ discSet N :=
  mem_discSet.mpr ⟨⟨by levels48 hN, NeZero.ne _⟩, CMScore504.fund_three⟩

private theorem hfac : FacOK N [(2,v),(3,1)] := facB_sound (by levels48 hN)

include ht in
private theorem ideal48 : idealSum N 3 χ 48 = 6 := by
  have hc : (fun p : PF N => condExp N 3 χ p) = (fun p => if p.val = 2 then 2 else 0) := by
    funext p
    have hd := hdisc3 hN
    rw [← BridgeAssembly.discSet_EC] at hd
    rw [← BridgeAssembly.condExp_EC,
      EvenCharacterTypes.condExp_eq_sExp ConductorLocal.result _ _ _ p.property,
      EpsLocalId.sExp_eq' N χ hd p.property]
    simp only [typesOf, List.map_cons, List.map_nil, List.cons.injEq] at ht
    have h : p.val = 2 ∨ p.val = 3 := (show ∀ q ∈ Nat.primeFactors N, q = 2 ∨ q = 3 by levels48 hN) _ p.property
    rcases h with h | h
    · rw [h, ht.1]
      decide +kernel
    · rw [h, ht.2.1]
      decide +kernel
  unfold idealSum
  simp_rw [show ∀ p : PF N, condExp N 3 χ p = if p.val = 2 then 2 else 0 from
    fun p => congrFun hc p]
  levels48 hN

include he ht in
private theorem three_bound : Module.finrank ℂ (cmSubspaceBy N χ 3) ≤ k := by
  classical
  have h3 : 3 ∣ N := by levels48 hN
  let L := {M : ℕ+ // (M : ℕ) ∣ N}
  let j : L := ⟨48, by levels48 hN⟩
  have hj : j ∈ (Finset.univ : Finset L) := Finset.mem_univ _
  have hu (M : L) := twice_cmCount χ (Or.inl rfl) CMScore504.fund_three h3 M
  have hn : classNum 3 = 1 := CMScore504.classNum_three
  have hij : idealSum N 3 χ j.val = 6 := ideal48 hN χ ht
  have hj2 : cmCount N χ 3 j.val ≤ 2 := primitive48 hN χ he ht
  have hh := evalTerm_eq χ (by levels48 hN) (hfac hN) (hdisc3 hN)
  rw [ht, show evalTerm [(2,v),(3,1)] [1,3] 3 = 2 * ((k : ℤ) + r) by levels48 hN] at hh
  suffices 2 * (Module.finrank ℂ (cmSubspaceBy N χ 3) : ℤ) + 2 * r ≤
      classNum 3 * ∏ p ∈ Nat.primeFactors N, EFactor N 3 χ p by omega
  rw [natCast_finrank_cmSubspaceBy, ← sum_card_divisors_mul_idealSum h3 χ,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj,
    add_assoc]
  apply add_le_add
  · refine Finset.sum_le_sum fun M _ => ?_
    rw [mul_left_comm, mul_left_comm (classNum 3 : ℤ)]
    exact mul_le_mul_of_nonneg_left (hu M) (by positivity)
  · rw [hn, hij, show (N / (j.val : ℕ)).divisors.card = r by change (N / 48).divisors.card = r; levels48 hN]
    rcases hN with ⟨_,_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> omega

include he ht in
private theorem cm_of_type48 : Module.finrank ℂ (cmSubspace N χ) ≤ k := by
  let fs : List (ℕ × ℕ) := [(2,v),(3,1)]
  let w (D : ℕ) := if D = 3 then (k : ℤ) else unitTerm fs [1,3] D
  have hd : discSet N = (discGen N fs).toFinset := by
    ext D
    rw [mem_discSet, List.mem_toFinset, ← disc_mem (hfac hN), Nat.mem_divisors]
  have hw : ((discGen N fs).map w).sum = (k : ℤ) := by levels48 hN
  have hnd : (discGen N fs).Nodup := by levels48 hN
  rw [← List.sum_toFinset _ hnd, ← hd] at hw
  suffices (Module.finrank ℂ (cmSubspace N χ) : ℤ) ≤ ∑ D ∈ discSet N, w D by
    rw [hw] at this
    exact_mod_cast this
  rw [finrank_cmSubspace]
  calc
    _ ≤ ∑ D ∈ discSet N, (Nat.card (cmIndexBy N χ D) : ℤ) := by
      exact_mod_cast card_cmIndex_le Ribet.count (N := N) (χ := χ) he
    _ ≤ _ := Finset.sum_le_sum fun D hD => by
      have ha : (Module.finrank ℂ (cmSubspaceBy N χ D) : ℤ) ≤ w D := by
        unfold w
        split
        · subst D
          exact_mod_cast three_bound hN χ he ht
        · have hb := unitTerm_bound χ he (by levels48 hN) (hfac hN) hD
          rw [ht] at hb
          exact hb
      rw [cmSubspaceBy, finrank_span_lrForm_image] at ha
      exact ha

end

theorem cm_96_of_type (χ : (ZMod 96)ˣ →* ℂˣ) (he : IsEvenChar χ)
    (ht : typesOf [(2,5),(3,1)] χ = [1,3]) : Module.finrank ℂ (cmSubspace 96 χ) ≤ 4 :=
  cm_of_type48 (r := 2) (.inl ⟨rfl,rfl,rfl,rfl⟩) χ he ht

theorem cm_192_of_type (χ : (ZMod 192)ˣ →* ℂˣ) (he : IsEvenChar χ)
    (ht : typesOf [(2,6),(3,1)] χ = [1,3]) : Module.finrank ℂ (cmSubspace 192 χ) ≤ 9 :=
  cm_of_type48 (r := 3) (.inr ⟨rfl,rfl,rfl,rfl⟩) χ he ht

#print axioms cm_96_of_type
#print axioms cm_192_of_type
end Paper60.OggPort.Scan
