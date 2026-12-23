import CheckEightMasks

/-! The 2-adic parity bit of a character is determined by its kernel mask. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Exact

open Paper60.IndependentWork.GenusEnumeration
open Paper60.FullScanWork.Fac69
open Paper60.CMBridgeWork.EvenCharacterTypes
open Paper60.CharacterHeckeWork.ConductorLocal

/-- At even level, test the CRT representative of `-1` on the 2-primary component
and `1` on every odd component. At odd level, use the representative `1`. -/
def parityOK (n u : ℕ) : Bool :=
  if n % 2 == 1 then u == 1 else
    u < n && u.Coprime n &&
      n.primeFactorsList.all (fun p =>
        let q := p ^ n.factorization p
        u % q == (if p == 2 then q - 1 else 1 % q))

variable {N : ℕ} [NeZero N] {m u : ℕ} {fs : List (ℕ × ℕ)}

private theorem neg_one_val (n : ℕ) [NeZero n] : (-1 : ZMod n).val = n - 1 := by
  cases n with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ n => exact ZMod.val_neg_one n

private theorem parityUnit_val (hp : 2 ∈ N.primeFactors) (hu : parityOK N u = true) :
    (↑(localEmb N ⟨2, hp⟩ (-1)) : ZMod N).val = u := by
  have he : N % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  simp only [parityOK, he, zero_ne_one, ite_false,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hu
  obtain ⟨⟨hlt, hc⟩, hmod⟩ := hu
  let w := ZMod.unitOfCoprime u hc
  let p : N.primeFactors := ⟨2, hp⟩
  have hw (q : N.primeFactors) :
      ZMod.castHom (Nat.ordProj_dvd N q) (ZMod ((q : ℕ) ^ N.factorization q)) (w : ZMod N) =
        if (q : ℕ) = 2 then -1 else 1 := by
    have hq := hmod q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp q.property)
    let k := (q : ℕ) ^ N.factorization q
    have : NeZero k := ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.property).ne_zero⟩
    change ZMod.castHom (Nat.ordProj_dvd N q) (ZMod k) (w : ZMod N) = _
    rw [ZMod.coe_unitOfCoprime, map_natCast]
    by_cases htwo : (q : ℕ) = 2
    · rw [ite_eq_left htwo] at hq ⊢
      calc
        (u : ZMod k) = (u % k : ℕ) := by rw [ZMod.natCast_mod]
        _ = (k - 1 : ℕ) := congrArg (fun t : ℕ => (t : ZMod k)) hq
        _ = -1 := by rw [← neg_one_val k, ZMod.natCast_zmod_val]
    · simp only [ite_eq_right htwo] at hq ⊢
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
      exact hq
  have hw' : w = localEmb N p (-1) := by
    have h := eq_localEmb N p w (fun q hq => by
      have hne : (q : ℕ) ≠ 2 := fun hh => hq (Subtype.ext hh)
      rw [hw, ite_eq_right hne])
    have hv : ZMod.unitsMap (Nat.ordProj_dvd N p) w = -1 := by
      apply Units.ext
      rw [ZMod.unitsMap_val]
      change ZMod.castHom (Nat.ordProj_dvd N p) _ (w : ZMod N) = -1
      rw [hw, ite_eq_left (show (p : ℕ) = 2 from rfl)]
    rwa [hv] at h
  change (↑(localEmb N p (-1)) : ZMod N).val = u
  rw [← hw', ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]

private theorem code_mod_two (hp : 2 ∈ N.primeFactors) (hv : validB N m = true)
    (hu : parityOK N u = true) (χ : (ZMod N)ˣ →* ℂˣ) (hk : χ.ker = maskSub m hv) :
    code N χ 2 % 2 = if m.testBit u then 0 else 1 := by
  let q : N.primeFactors := ⟨2, hp⟩
  let ψ := localChar N χ 2
  have hval : ψ (-1) = ((χ (localEmb N q (-1)) : ℂˣ) : ℂ) :=
    localChar_neg_one N χ q
  have he : ψ (-1) = 1 ↔ m.testBit u = true := by
    rw [hval]
    change ((χ (localEmb N q (-1)) : ℂˣ) : ℂ) = ((1 : ℂˣ) : ℂ) ↔ _
    rw [Units.val_inj, ← MonoidHom.mem_ker, hk, mem_maskSub, parityUnit_val hp hu]
  change localCode 2 (N.factorization 2) ψ % 2 = _
  rw [localCode_two, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := uOf_le ψ; omega)]
  rcases mul_self_eq_one_iff.mp (apply_neg_one_sq ψ) with h | h
  · rw [uOf, ite_eq_right (by rw [h]; norm_num), (he.mp h)]
    rfl
  · have hnot : m.testBit u ≠ true := by
      intro ht
      have h' := he.mpr ht
      rw [h] at h'
      norm_num at h'
    have hfalse : m.testBit u = false := Bool.eq_false_iff.mpr hnot
    rw [uOf, ite_eq_left h, hfalse]
    rfl

/-- Compute the entire type tuple from the kernel mask, including the 2-adic parity bit. -/
theorem exact_codes (hf : FacOK N fs) (hv : validB N m = true) (hu : parityOK N u = true)
    (χ : (ZMod N)ˣ →* ℂˣ) (hk : χ.ker = maskSub m hv) :
    typesOf fs χ = Kernel.codesB fs (Kernel.conductor N m 1) (Kernel.conductor N m 2)
      (if m.testBit u then 0 else 1) := by
  rw [Kernel.codesB_eq hf hv χ hk]
  unfold Kernel.codesB
  apply List.map_congr_left
  intro pe hpe
  by_cases hp : pe.1 = 2
  · have h2 : 2 ∈ N.primeFactors := by
      rw [hf.primeFactors, List.mem_toFinset, ← hp]
      exact List.mem_map_of_mem hpe
    rw [code_mod_two h2 hv hu χ hk]
  · simp only [Kernel.localTypeB, ite_eq_right hp]

example : parityOK 243 1 = true := by decide +kernel
example : parityOK 6912 5887 = true := by decide +kernel

#print axioms exact_codes

end Paper60.OggPort.Scan.Exact
