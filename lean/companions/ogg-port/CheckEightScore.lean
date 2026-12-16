import CheckEightConductor
import CheckEightCode
import CheckEightSharper

/-! # Bounding a character contribution from the kernel

At odd primes the two conductors determine the code. At 2 we use the
larger of the two bounds if the conductor leaves the parity undetermined.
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

def localTypeB (d s b p : ℕ) : ℕ :=
  let v := vF p d
  if p = 2 then
    if v = 0 then 0 else if v = 2 then 1 else 2 * (v - 2) + b
  else 2 * v + (if v = 1 ∧ vF p s = 0 then 1 else 0)

def codesB (fs : List (ℕ × ℕ)) (d s b : ℕ) : List ℕ :=
  fs.map fun pe => localTypeB d s b pe.1

open FullScanWork.Check69

def genusB (n m s : ℕ) : ℕ :=
  let i := n.totient / s
  (12 + psiB n * i - (3 * (e2B n m * i) + 4 * (e3B n m * i) + 6 * cuspB n m s)) / 12

theorem genusB_eq (hv : validB N m = true) :
    genusB N m (sizeB N m) = Analytic.genus (gammaDelta N (maskSub m hv)) := by
  have := twelve_mul_genus_maskSub m hv
  unfold genusB
  dsimp only
  omega

def genusZeroB (n : ℕ) (fs : List (ℕ × ℕ)) : ℕ :=
  (thrF n fs + 12).toNat / 12

theorem genusZeroB_eq {fs : List (ℕ × ℕ)} (hf : FacOK N fs) :
    genusZeroB N fs = Analytic.genus (Gamma0 N) := by
  unfold genusZeroB
  rw [← thr_eq hf]
  have := Genus69.twelve_genus N
  omega

abbrev Improvement := List ℕ → ℕ → ℕ

def Sound (n : ℕ) [NeZero n] (fs : List (ℕ × ℕ)) (f : Improvement) : Prop :=
  ∀ (χ : (ZMod n)ˣ →* ℂˣ), DimensionBridge.IsEvenChar χ →
    ∀ b : ℕ, Module.finrank ℂ (cmSubspace n χ) ≤ b →
      Module.finrank ℂ (cmSubspace n χ) ≤ f (typesOf fs χ) b

def unchanged : Improvement := fun _ b => b

theorem sound_unchanged (fs : List (ℕ × ℕ)) : Sound N fs unchanged :=
  fun _ _ _ h => h

def scoreB (n : ℕ) (fs : List (ℕ × ℕ)) (t : ℕ) (f : Improvement) (m z : ℕ) : ℕ :=
  let d := conductor n m 1
  if d = 1 then t else
    let s := conductor n m 2
    let u := fun b =>
      let cs := codesB fs d s b
      if selEven fs cs then f cs (unitScore n fs cs).toNat else 0
    min (genusB n m z - genusZeroB n fs) (max (u 0) (u 1))

variable {fs : List (ℕ × ℕ)}

theorem codesB_eq (hf : FacOK N fs) (hv : validB N m = true)
    (χ : (ZMod N)ˣ →* ℂˣ) (hk : χ.ker = maskSub m hv) :
    typesOf fs χ = codesB fs (conductor N m 1) (conductor N m 2) (code N χ 2 % 2) := by
  rw [conductor_eq hv χ hk, conductor_eq hv χ hk, show χ ^ (1 : ℕ) = χ from _root_.pow_one χ]
  unfold typesOf codesB
  apply List.map_congr_left
  intro pe hpe
  have hp : pe.1 ∈ N.primeFactors := by
    rw [hf.primeFactors, List.mem_toFinset]
    exact List.mem_map_of_mem hpe
  have h := code_of_conductors χ hp
  dsimp only at h
  dsimp only [localTypeB]
  rw [vF_eq (hf.prime pe hpe), vF_eq (hf.prime pe hpe)]
  by_cases h2 : pe.1 = 2
  · rw [ite_eq_left h2, h2] at h ⊢
    split_ifs <;> omega
  · rw [ite_eq_right h2] at h ⊢
    exact h

theorem le_scoreB {t : ℕ} {f : Improvement} (himp : Sound N fs f) (ht : (N, t) ∈ eightTrivial) (hn : N ≤ 10^7)
    (hf : FacOK N fs) (hd : (discGen N fs).Nodup) (hv : validB N m = true)
    (χ : (ZMod N)ˣ →* ℂˣ) (hk : χ.ker = maskSub m hv) :
    Module.finrank ℂ (cmSubspace N χ) ≤ scoreB N fs t f m (sizeB N m) := by
  have hev : DimensionBridge.IsEvenChar χ := by
    change χ (-1) = 1
    rw [← MonoidHom.mem_ker, hk]
    exact neg_one_mem_maskSub _
  have hb := finrank_le_unitScore χ hev hn hf hd
  have hb' := himp χ hev (unitScore N fs (typesOf fs χ)).toNat (by omega)
  have he := ((evenSel_iff hf _).mp (EvenCharacterTypes.evenSelection_code N χ hev)).2
  change selEven fs (typesOf fs χ) = true at he
  rw [codesB_eq hf hv χ hk] at hb' he
  unfold scoreB
  dsimp only
  split
  · next h1 =>
    rw [conductor_eq hv χ hk, show χ ^ (1 : ℕ) = χ from _root_.pow_one χ, ← DirichletCharacter.eq_one_iff_conductor_eq_one] at h1
    have hc : χ = 1 := by
      ext x
      have hh := congrArg (fun ψ : DirichletCharacter ℂ N => ψ (x : ZMod N)) h1
      simpa using hh
    rw [hc]
    exact cm_eightTrivial ht
  · next h1 =>
    have hne : χ ≠ 1 := by
      intro hx
      apply h1
      rw [conductor_eq hv χ hk, show χ ^ (1 : ℕ) = χ from _root_.pow_one χ,
        ← DirichletCharacter.eq_one_iff_conductor_eq_one, hx]
      ext u
      simp
    apply le_min
    · have h := cm_ker χ hne
      rw [hk] at h
      rw [genusB_eq hv, genusZeroB_eq hf]
      omega
    · rcases (show code N χ 2 % 2 = 0 ∨ code N χ 2 % 2 = 1 by omega) with h | h
      · rw [h] at hb' he
        exact le_max_of_le_left (by rw [ite_eq_left he]; exact hb')
      · rw [h] at hb' he
        exact le_max_of_le_right (by rw [ite_eq_left he]; exact hb')

#print axioms codesB_eq
#print axioms le_scoreB
end Paper60.OggPort.Scan.Kernel
