import L82Hecke128
import L82SharedKernels
import CheckDiamondHeckeCompare

/-! # The cusp-form premise `Cusp128min` of Worker 3, certified (Worker 1)

All eight Hecke identities of `Paper60.Lemma82.Cusp128min` on `S₂(Γ_Δ(128))` and the rank bound
`rank P128a ≤ 7` are proved from the 17-element eta-quotient basis of `L82Hecke128`: every operator
`eval z` acts on each family by an explicit ℚ-matrix (Acts framework); the matrices vanish
(`decide +kernel`). The rank bound uses the factorisations `P128a = U·V` (inner dimensions 5 and 2,
from `w1/gen_hecke128.py`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace Paper60.Lemma82.Cusp128

open Paper60.Lemma82 Paper60.Lemma82.Forms128 Paper60.OggPort.DiamondCompare
open Paper60.IndependentWork.HeckeInclusion Paper60.NearHurwitzWork Paper60.CMComparison
open Paper60.OggHecke

noncomputable section

local notation "E128" => cuspHeckeEval 128 L128.D128 ∅
local notation "ev" => eval 128 L128.D128

def PlusPaM : Matrix (Fin 9) (Fin 9) ℚ := ![![-128, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -128, 0, 0, 0, 0, 0], ![0, 0, -128, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -128, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -128, 0, 0, 0, 0], ![0, 0, 0, -128, 128, 0, 0, 0, 0], ![0, 0, 0, 512, 0, 0, 0, 64, 0], ![0, 0, 0, 0, 0, 0, 0, -128, 0], ![0, 0, 0, -128, 0, 0, 0, 0, 0]]
def PlusU : Matrix (Fin 9) (Fin 5) ℚ := ![![-128, 0, 0, 0, 0], ![0, 0, -128, 0, 0], ![0, -128, 0, 0, 0], ![0, 0, -128, 0, 0], ![0, 0, 0, -128, 0], ![0, 0, -128, 128, 0], ![0, 0, 512, 0, 64], ![0, 0, 0, 0, -128], ![0, 0, -128, 0, 0]]
def PlusV : Matrix (Fin 5) (Fin 9) ℚ := ![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0]]
def MinusPaM : Matrix (Fin 8) (Fin 8) ℚ := ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, -128, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -32, -32, -32], ![0, 0, 0, 0, 0, -32, -32, -32], ![0, 0, 0, 0, 0, -64, -64, -64]]
def MinusU : Matrix (Fin 8) (Fin 2) ℚ := ![![0, 0], ![-128, 0], ![0, 0], ![0, 0], ![0, 0], ![0, -32], ![0, -32], ![0, -64]]
def MinusV : Matrix (Fin 2) (Fin 8) ℚ := ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 1, 1]]


def PlusPbM : Matrix (Fin 9) (Fin 9) ℚ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]]
def MinusPbM : Matrix (Fin 8) (Fin 8) ℚ := ![![-64, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -64, 0, 0, 0, 0, 0], ![0, 0, 0, -64, 0, 0, 0, 0], ![0, 0, 0, 0, -64, 0, 0, 0], ![0, 0, 0, 0, 0, -48, 16, 16], ![0, 0, 0, 0, 0, 16, -48, 16], ![0, 0, 0, 0, 0, 32, 32, -32]]

section
variable {n : ℕ} {b : Fin n → SX}

theorem actsE_mul {z w : PolynomialAt 128} {A B : Matrix (Fin n) (Fin n) ℚ}
    (h₁ : Acts (ev z) b A) (h₂ : Acts (ev w) b B) : Acts (ev (z * w)) b (A * B) := by
  rw [map_mul]; exact acts_mul h₁ h₂
theorem actsE_add {z w : PolynomialAt 128} {A B : Matrix (Fin n) (Fin n) ℚ}
    (h₁ : Acts (ev z) b A) (h₂ : Acts (ev w) b B) : Acts (ev (z + w)) b (A + B) := by
  rw [map_add]; exact acts_add h₁ h₂
theorem actsE_sub {z w : PolynomialAt 128} {A B : Matrix (Fin n) (Fin n) ℚ}
    (h₁ : Acts (ev z) b A) (h₂ : Acts (ev w) b B) : Acts (ev (z - w)) b (A - B) := by
  rw [map_sub]; exact acts_sub h₁ h₂
theorem actsE_pow {z : PolynomialAt 128} {A : Matrix (Fin n) (Fin n) ℚ}
    (h : Acts (ev z) b A) (k : ℕ) : Acts (ev (z ^ k)) b (A ^ k) := by
  rw [map_pow]; exact acts_pow h k
theorem actsE_C (c : ℤ) : Acts (ev (MvPolynomial.C c)) b (c : Matrix (Fin n) (Fin n) ℚ) := by
  rw [eq_intCast MvPolynomial.C c, map_intCast]; exact acts_intCast b c
theorem actsE_one : Acts (ev 1) b (1 : Matrix (Fin n) (Fin n) ℚ) := by
  rw [map_one]; exact acts_one b
theorem actsE_ofNat (k : ℕ) [k.AtLeastTwo] :
    Acts (ev (OfNat.ofNat k)) b (((k : ℤ) : Matrix (Fin n) (Fin n) ℚ)) := by
  rw [map_ofNat, show (OfNat.ofNat k : Module.End ℂ SX) = ((k : ℤ) : Module.End ℂ SX) by
    rw [Int.cast_natCast]; rfl]
  exact acts_intCast b (k : ℤ)
end

theorem ev_t3 : ev (tVar 128 p3 n3) = T3X := eval_hecke 128 L128.D128 p3 n3
theorem ev_t5 : ev (tVar 128 p5 n5) = T5X := eval_hecke 128 L128.D128 p5 n5
theorem ev_d3 : ev (dVar 128 p3 n3) = D3 := eval_diamond 128 L128.D128 _
theorem ev_d5 : ev (dVar 128 p5 n5) = D5 := eval_diamond 128 L128.D128 _

theorem aT3p : Acts (ev (tVar 128 p3 n3)) plusPiece Plus.T3 := by rw [ev_t3]; exact T3X_plus
theorem aT3m : Acts (ev (tVar 128 p3 n3)) minusPiece Minus.T3 := by rw [ev_t3]; exact T3X_minus
theorem aT5p : Acts (ev (tVar 128 p5 n5)) plusPiece Plus.T5 := by rw [ev_t5]; exact T5X_plus
theorem aT5m : Acts (ev (tVar 128 p5 n5)) minusPiece Minus.T5 := by rw [ev_t5]; exact T5X_minus
theorem aD3p : Acts (ev (dVar 128 p3 n3)) plusPiece (1 : ℤ) := by rw [ev_d3]; exact acts_D3_plus
theorem aD3m : Acts (ev (dVar 128 p3 n3)) minusPiece (-1 : ℤ) := by rw [ev_d3]; exact acts_D3_minus
theorem aD5p : Acts (ev (dVar 128 p5 n5)) plusPiece (1 : ℤ) := by rw [ev_d5]; exact acts_D5_plus
theorem aD5m : Acts (ev (dVar 128 p5 n5)) minusPiece (-1 : ℤ) := by rw [ev_d5]; exact acts_D5_minus

theorem acts_zero {n : ℕ} {O : Module.End ℂ SX} {b : Fin n → SX} {M : Matrix (Fin n) (Fin n) ℚ}
    (h : Acts O b M) (hM : M = 0) : ∀ i, O (b i) = 0 := by
  intro i
  rw [h i, hM]
  simp


theorem acts_congr {n : ℕ} {O : Module.End ℂ SX} {b : Fin n → SX} {A B : Matrix (Fin n) (Fin n) ℚ}
    (h : Acts O b A) (e : A = B) : Acts O b B := e ▸ h

macro "acts_tac0" : tactic => `(tactic| repeat' first
  | with_reducible exact aT3p | with_reducible exact aT3m | with_reducible exact aT5p | with_reducible exact aT5m
  | with_reducible exact aD3p | with_reducible exact aD3m | with_reducible exact aD5p | with_reducible exact aD5m
  | with_reducible exact actsE_one | with_reducible apply actsE_C | with_reducible apply actsE_ofNat
  | with_reducible apply actsE_mul | with_reducible apply actsE_add | with_reducible apply actsE_sub | with_reducible apply actsE_pow)

theorem aPap : Acts (ev P128a) plusPiece PlusPaM :=
  acts_congr (by simp only [P128a]; acts_tac0) (by decide +kernel)
theorem aPam : Acts (ev P128a) minusPiece MinusPaM :=
  acts_congr (by simp only [P128a]; acts_tac0) (by decide +kernel)
theorem aPbp : Acts (ev P128b) plusPiece PlusPbM :=
  acts_congr (by simp only [P128b]; acts_tac0) (by decide +kernel)
theorem aPbm : Acts (ev P128b) minusPiece MinusPbM :=
  acts_congr (by simp only [P128b]; acts_tac0) (by decide +kernel)

macro "acts_tac" : tactic => `(tactic| repeat' first
  | with_reducible exact aPap | with_reducible exact aPam | with_reducible exact aPbp | with_reducible exact aPbm
  | with_reducible exact aT3p | with_reducible exact aT3m | with_reducible exact aT5p | with_reducible exact aT5m
  | with_reducible exact aD3p | with_reducible exact aD3m | with_reducible exact aD5p | with_reducible exact aD5m
  | with_reducible exact actsE_one | with_reducible apply actsE_C | with_reducible apply actsE_ofNat
  | with_reducible apply actsE_mul | with_reducible apply actsE_add | with_reducible apply actsE_sub | with_reducible apply actsE_pow)

/-- From vanishing on both families to vanishing of `E128 z`. -/
theorem E128_zero {z : PolynomialAt 128} {M₁ : Matrix (Fin 9) (Fin 9) ℚ}
    {M₂ : Matrix (Fin 8) (Fin 8) ℚ} (h₁ : Acts (ev z) plusPiece M₁) (h₂ : Acts (ev z) minusPiece M₂)
    (z₁ : M₁ = 0) (z₂ : M₂ = 0) : E128 z = 0 :=
  eval_kernel 128 L128.D128 z (ext_pieces _ (acts_zero h₁ z₁) (acts_zero h₂ z₂))

macro "cusp_tac" : tactic => `(tactic| (
  try simp only [plusFactor, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  refine E128_zero (by acts_tac) (by acts_tac) (by decide +kernel) (by decide +kernel)))

theorem c1 : E128 (dVar 128 p3 n3 ^ 2 - 1) = 0 := by cusp_tac
theorem c2 : E128 (tVar 128 p3 n3 * P128a) = 0 := by cusp_tac
theorem c3 : E128 (([2, -2].map (plusFactor 128 p3 n3)).prod * (MvPolynomial.C (-128) - P128a)) = 0 := by
  cusp_tac
theorem c4 : E128 (dVar 128 p5 n5 ^ 2 - 1) = 0 := by cusp_tac
theorem c5 : E128 (tVar 128 p5 n5 * P128b) = 0 := by cusp_tac
theorem c6 : E128 (([6].map (plusFactor 128 p5 n5)).prod * (MvPolynomial.C (-64) - P128b)) = 0 := by
  cusp_tac
theorem c7 : E128 ((1 + dVar 128 p5 n5) * P128b) = 0 := by cusp_tac
theorem c8 : E128 ((1 - dVar 128 p5 n5) *
    ((MvPolynomial.C (-128) - P128a) * (MvPolynomial.C (-64) - P128b))) = 0 := by cusp_tac


theorem plusPaUV : PlusPaM = PlusU * PlusV := by decide +kernel
theorem minusPaUV : MinusPaM = MinusU * MinusV := by decide +kernel

/-- The seven spanning vectors of the image of `P128a`. -/
def w7 : Fin 5 ⊕ Fin 2 → SX :=
  Sum.elim (fun k => ∑ j, ((PlusU j k : ℚ) : ℂ) • plusPiece j)
    (fun k => ∑ j, ((MinusU j k : ℚ) : ℂ) • minusPiece j)

theorem image_mem {n r : ℕ} {b : Fin n → SX} {M : Matrix (Fin n) (Fin n) ℚ}
    {U : Matrix (Fin n) (Fin r) ℚ} {V : Matrix (Fin r) (Fin n) ℚ} (h : Acts (ev P128a) b M)
    (hM : M = U * V) (w : Fin r → SX) (hw : ∀ k, w k = ∑ j, ((U j k : ℚ) : ℂ) • b j)
    (S : Submodule ℂ SX) (hS : ∀ k, w k ∈ S) (i : Fin n) : ev P128a (b i) ∈ S := by
  have e : ev P128a (b i) = ∑ k, ((V k i : ℚ) : ℂ) • w k := by
    rw [h i, hM]
    simp only [hw, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [e]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hS k)

theorem rank_ev : Module.finrank ℂ (LinearMap.range (ev P128a)) ≤ 7 := by
  set S := Submodule.span ℂ (Set.range w7)
  have hS : LinearMap.range (ev P128a) ≤ S := by
    rintro y ⟨f, rfl⟩
    obtain ⟨p, hp, m, hm, rfl⟩ := Submodule.mem_sup.mp (sup_W ▸ Submodule.mem_top (x := f))
    rw [map_add]
    refine S.add_mem ?_ ?_
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hp
      rw [map_sum]
      exact S.sum_mem fun i _ => by
        rw [map_smul]
        exact S.smul_mem _ (image_mem aPap plusPaUV (fun k => w7 (Sum.inl k)) (fun k => rfl) S
          (fun k => Submodule.subset_span ⟨_, rfl⟩) i)
    · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
      rw [map_sum]
      exact S.sum_mem fun i _ => by
        rw [map_smul]
        exact S.smul_mem _ (image_mem aPam minusPaUV (fun k => w7 (Sum.inr k)) (fun k => rfl) S
          (fun k => Submodule.subset_span ⟨_, rfl⟩) i)
  calc Module.finrank ℂ (LinearMap.range (ev P128a)) ≤ Module.finrank ℂ S :=
        Submodule.finrank_mono hS
    _ ≤ Fintype.card (Fin 5 ⊕ Fin 2) := finrank_range_le_card _
    _ = 7 := by simp

theorem rank128 : Module.finrank ℂ (LinearMap.range (E128 P128a)) ≤ 7 := by
  have e : LinearMap.range (ev P128a) =
      (LinearMap.range (E128 P128a)).map (identify 128 L128.D128).toLinearMap := by
    change LinearMap.range ((identify 128 L128.D128).conj (E128 P128a)) = _
    rw [LinearEquiv.conj_apply, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      LinearMap.range_comp]
  have h := rank_ev
  rw [e, LinearEquiv.finrank_map_eq] at h
  exact h

/-- **Worker 3's premise at N = 128, certified.** -/
theorem cusp128min : Cusp128min := ⟨c1, c2, c3, c4, c5, c6, c7, c8, rank128⟩

end

end Paper60.Lemma82.Cusp128

#print axioms Paper60.Lemma82.Cusp128.cusp128min
