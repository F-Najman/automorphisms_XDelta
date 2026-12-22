import L82Hecke144
import L82SharedKernels

/-! # Discharging Worker 3's `Cusp144min` (Lemma 8.2(b) at N = 144) (Worker 2)

On S₂(Γ_Δ(144)), Δ = ⟨−1, 11, 71⟩ (Table 1 entry 40), the 25 eta quotients of `L82Forms144Modular`
form a basis (`L82Hecke144`); ⟨5⟩, ⟨19⟩ act by +1 on the thirteen plus forms and by −1 on the twelve
minus forms, and T₅, T₁₉ act by the matrices `Plus.T5`, `Plus.T19`, `Minus.T5`, `Minus.T19`.
Each of the eight identities of `Cusp144min` is rewritten in the commutative ring of Hecke
polynomials as `x = r * k`, where the "killer" `k` acts by the zero matrix on the relevant family
(minimal polynomials: plus T₅(T₅² − 4) = 0, (T₁₉² − 16)(T₁₉² − 64) = 0; minus
T₅(T₅² + 2)(T₅² + 18) = 0, T₁₉(T₁₉² + 12) = 0, T₅T₁₉ = 0). The rank bound comes from explicit
rank-four factorizations of P144a(T₅) on each family (`w2/n144/ids144.py`). -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Paper60.Lemma82.Cusp144

open Paper60.Lemma82 Paper60.Lemma82.Forms144 Paper60.IndependentWork.HeckeInclusion
open Paper60.OggPort Paper60.OggHecke Module

noncomputable section

local notation "ev" => Paper60.OggPort.DiamondCompare.eval 144 Forms144.Da

theorem ev_t5 : ev (tVar 144 p5 n5') = T5X := DiamondCompare.eval_hecke 144 Da p5 n5'
theorem ev_t19 : ev (tVar 144 p19 n19) = T19X := DiamondCompare.eval_hecke 144 Da p19 n19
theorem ev_d5 : ev (dVar 144 p5 n5') = D5 := DiamondCompare.eval_diamond 144 Da _
theorem ev_d19 : ev (dVar 144 p19 n19) = D19 := DiamondCompare.eval_diamond 144 Da _

/-- `ev x` acts on the family `b` by `M`. -/
def ActsP {n : ℕ} (x : MvPolynomial (GoodHeckeGen 144 ∅) ℤ) (b : Fin n → SX)
    (M : Matrix (Fin n) (Fin n) ℚ) : Prop := Acts (ev x) b M

theorem actsP_mul {n : ℕ} {x y} {b : Fin n → SX} {M N : Matrix (Fin n) (Fin n) ℚ}
    (h₁ : ActsP x b M) (h₂ : ActsP y b N) : ActsP (x * y) b (M * N) := by
  unfold ActsP at *; rw [map_mul]; exact acts_mul h₁ h₂

theorem actsP_add {n : ℕ} {x y} {b : Fin n → SX} {M N : Matrix (Fin n) (Fin n) ℚ}
    (h₁ : ActsP x b M) (h₂ : ActsP y b N) : ActsP (x + y) b (M + N) := by
  unfold ActsP at *; rw [map_add]; exact acts_add h₁ h₂

theorem actsP_sub {n : ℕ} {x y} {b : Fin n → SX} {M N : Matrix (Fin n) (Fin n) ℚ}
    (h₁ : ActsP x b M) (h₂ : ActsP y b N) : ActsP (x - y) b (M - N) := by
  unfold ActsP at *; rw [map_sub]; exact acts_sub h₁ h₂

theorem actsP_neg {n : ℕ} {x} {b : Fin n → SX} {M : Matrix (Fin n) (Fin n) ℚ}
    (h : ActsP x b M) : ActsP (-x) b (-M) := by
  unfold ActsP at *; rw [map_neg]; exact acts_neg h

theorem actsP_pow {n : ℕ} {x} {b : Fin n → SX} {M : Matrix (Fin n) (Fin n) ℚ}
    (h : ActsP x b M) (k : ℕ) : ActsP (x ^ k) b (M ^ k) := by
  unfold ActsP at *; rw [map_pow]; exact acts_pow h k

theorem actsP_intCast {n : ℕ} (b : Fin n → SX) (c : ℤ) :
    ActsP (c : MvPolynomial (GoodHeckeGen 144 ∅) ℤ) b (c : Matrix (Fin n) (Fin n) ℚ) := by
  unfold ActsP; rw [map_intCast]; exact acts_intCast b c

theorem actsP_C {n : ℕ} (b : Fin n → SX) (c : ℤ) :
    ActsP (MvPolynomial.C c) b (c : Matrix (Fin n) (Fin n) ℚ) := by
  rw [show (MvPolynomial.C c : MvPolynomial (GoodHeckeGen 144 ∅) ℤ) = (c : MvPolynomial _ ℤ) from
    eq_intCast MvPolynomial.C c]
  exact actsP_intCast b c

theorem actsP_ofNat {n : ℕ} (b : Fin n → SX) (m : ℕ) [m.AtLeastTwo] :
    ActsP (OfNat.ofNat m : MvPolynomial (GoodHeckeGen 144 ∅) ℤ) b
      ((m : ℕ) : Matrix (Fin n) (Fin n) ℚ) := by
  have h := actsP_intCast b (m : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at h
  exact h

theorem actsP_one {n : ℕ} (b : Fin n → SX) :
    ActsP (1 : MvPolynomial (GoodHeckeGen 144 ∅) ℤ) b 1 := by
  unfold ActsP; rw [map_one]; exact acts_one b

theorem t5_plus : ActsP (tVar 144 p5 n5') plusPiece Plus.T5 := by unfold ActsP; rw [ev_t5]; exact T5X_plus
theorem t5_minus : ActsP (tVar 144 p5 n5') minusPiece Minus.T5 := by unfold ActsP; rw [ev_t5]; exact T5X_minus
theorem t19_plus : ActsP (tVar 144 p19 n19) plusPiece Plus.T19 := by unfold ActsP; rw [ev_t19]; exact T19X_plus
theorem t19_minus : ActsP (tVar 144 p19 n19) minusPiece Minus.T19 := by unfold ActsP; rw [ev_t19]; exact T19X_minus
theorem d5_plus : ActsP (dVar 144 p5 n5') plusPiece ((1 : ℤ) : Matrix (Fin 13) (Fin 13) ℚ) := by
  unfold ActsP; rw [ev_d5]; exact acts_D5_plus
theorem d5_minus : ActsP (dVar 144 p5 n5') minusPiece ((-1 : ℤ) : Matrix (Fin 12) (Fin 12) ℚ) := by
  unfold ActsP; rw [ev_d5]; exact acts_D5_minus
theorem d19_plus : ActsP (dVar 144 p19 n19) plusPiece ((1 : ℤ) : Matrix (Fin 13) (Fin 13) ℚ) := by
  unfold ActsP; rw [ev_d19]; exact acts_D19_plus
theorem d19_minus : ActsP (dVar 144 p19 n19) minusPiece ((-1 : ℤ) : Matrix (Fin 12) (Fin 12) ℚ) := by
  unfold ActsP; rw [ev_d19]; exact acts_D19_minus

/-- A product whose right factor acts by zero kills the family. -/
theorem kill {n : ℕ} {b : Fin n → SX} (x r k : MvPolynomial (GoodHeckeGen 144 ∅) ℤ)
    (h : x = r * k) {M : Matrix (Fin n) (Fin n) ℚ} (hk : ActsP k b M) (hM : M = 0) (i : Fin n) :
    ev x (b i) = 0 := by
  rw [h, map_mul, mul_apply_eq_comp, hk i, hM]
  simp

theorem ext_ev (x : MvPolynomial (GoodHeckeGen 144 ∅) ℤ)
    (hp : ∀ i, ev x (plusPiece i) = 0) (hm : ∀ i, ev x (minusPiece i) = 0) :
    cuspHeckeEval 144 Paper60.NearHurwitzWork.L144.D144 ∅ x = 0 :=
  DiamondCompare.eval_kernel 144 Da x (ext_pieces _ hp hm)

local notation "t5" => tVar 144 p5 n5'
local notation "t19" => tVar 144 p19 n19
local notation "e5" => dVar 144 p5 n5'
local notation "e19" => dVar 144 p19 n19

def PlusU : Matrix (Fin 13) (Fin 4) ℚ := ![![-144, 0, 0, 0], ![0, -144, 0, 0], ![0, 0, -144, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -144], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

def PlusV : Matrix (Fin 4) (Fin 13) ℚ := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]]

def MinusU : Matrix (Fin 12) (Fin 4) ℚ := ![![72, 0, 0, -144], ![648, 0, 0, -1296], ![0, 0, 0, 0], ![-144, 0, 0, 0], ![0, -144, 0, 0], ![0, 0, -144, 0], ![0, 0, 0, 0], ![0, 0, 0, -144], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

def MinusV : Matrix (Fin 4) (Fin 12) ℚ := ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]



local notation "ofN" => actsP_ofNat _
local notation "one" => actsP_one _
local notation "E144" => cuspHeckeEval 144 Paper60.NearHurwitzWork.L144.D144 ∅

macro "norm144" : tactic => `(tactic| (simp only [P144a, P144b, plusFactor, List.map_cons,
  List.map_nil, List.prod_cons, List.prod_nil, mul_one, map_neg, map_ofNat, map_mul, map_natCast,
  Nat.cast_ofNat]) <;> ring)

theorem id1 : E144 (e5 ^ 2 - 1) = 0 :=
  ext_ev _ (kill _ 1 (e5 ^ 2 - 1) (by ring) (actsP_sub (actsP_pow d5_plus 2) one) (by decide +kernel))
    (kill _ 1 (e5 ^ 2 - 1) (by ring) (actsP_sub (actsP_pow d5_minus 2) one) (by decide +kernel))

theorem id2 : E144 (t5 * P144a) = 0 :=
  ext_ev _ (kill _ ((t5 ^ 2 + 2) * (t5 ^ 2 + 18)) (t5 * (t5 ^ 2 - 4)) (by norm144) (actsP_mul t5_plus (actsP_sub (actsP_pow t5_plus 2) (ofN 4)))
      (by decide +kernel))
    (kill _ 1 (t5 * ((t5 ^ 2 - 4) * (t5 ^ 2 + 2) * (t5 ^ 2 + 18))) (by norm144) (actsP_mul t5_minus (actsP_mul (actsP_mul (actsP_sub (actsP_pow t5_minus 2) (ofN 4)) (actsP_add (actsP_pow t5_minus 2) (ofN 2))) (actsP_add (actsP_pow t5_minus 2) (ofN 18))))
      (by decide +kernel))

theorem id3 : E144 (([6, -8, 8].map (plusFactor 144 p5 n5')).prod *
    (MvPolynomial.C (-144) - P144a)) = 0 :=
  ext_ev _
    (kill _ (-((t5 ^ 2 - 10 * e5 - 8) * (t5 ^ 2 - 10 * e5 + 8) * t5 * (t5 ^ 4 + 16 * t5 ^ 2 - 44)))
      (t5 * (t5 ^ 2 - 10 * e5 + 6)) (by norm144) (actsP_mul t5_plus (actsP_add (actsP_sub (actsP_pow t5_plus 2) (actsP_mul (ofN 10) d5_plus)) (ofN 6))) (by decide +kernel))
    (kill _ (-((t5 ^ 2 - 10 * e5 + 6) * t5 * (t5 ^ 4 + 16 * t5 ^ 2 - 44)))
      (t5 * (t5 ^ 2 - 10 * e5 - 8) * (t5 ^ 2 - 10 * e5 + 8)) (by norm144) (actsP_mul (actsP_mul t5_minus (actsP_sub (actsP_sub (actsP_pow t5_minus 2) (actsP_mul (ofN 10) d5_minus)) (ofN 8))) (actsP_add (actsP_sub (actsP_pow t5_minus 2) (actsP_mul (ofN 10) d5_minus)) (ofN 8)))
      (by decide +kernel))

theorem id4 : E144 (e19 ^ 2 - 1) = 0 :=
  ext_ev _ (kill _ 1 (e19 ^ 2 - 1) (by ring) (actsP_sub (actsP_pow d19_plus 2) one) (by decide +kernel))
    (kill _ 1 (e19 ^ 2 - 1) (by ring) (actsP_sub (actsP_pow d19_minus 2) one) (by decide +kernel))

theorem id5 : E144 (t19 * P144b) = 0 :=
  ext_ev _ (kill _ (t19 * (t19 ^ 2 + 12)) ((t19 ^ 2 - 16) * (t19 ^ 2 - 64)) (by norm144)
      (actsP_mul (actsP_sub (actsP_pow t19_plus 2) (ofN 16)) (actsP_sub (actsP_pow t19_plus 2) (ofN 64))) (by decide +kernel))
    (kill _ ((t19 ^ 2 - 16) * (t19 ^ 2 - 64)) (t19 * (t19 ^ 2 + 12)) (by norm144) (actsP_mul t19_minus (actsP_add (actsP_pow t19_minus 2) (ofN 12)))
      (by decide +kernel))

theorem id6 : E144 (([22, -26].map (plusFactor 144 p19 n19)).prod *
    (MvPolynomial.C 12288 - P144b)) = 0 :=
  ext_ev _
    (kill _ (-(t19 ^ 2 * (t19 ^ 4 - 68 * t19 ^ 2 + 64)))
      ((t19 ^ 2 - 38 * e19 + 22) * (t19 ^ 2 - 38 * e19 - 26)) (by norm144) (actsP_mul (actsP_add (actsP_sub (actsP_pow t19_plus 2) (actsP_mul (ofN 38) d19_plus)) (ofN 22)) (actsP_sub (actsP_sub (actsP_pow t19_plus 2) (actsP_mul (ofN 38) d19_plus)) (ofN 26)))
      (by decide +kernel))
    (kill _ (-((t19 ^ 2 - 38 * e19 + 22) * t19 * (t19 ^ 4 - 68 * t19 ^ 2 + 64)))
      (t19 * (t19 ^ 2 - 38 * e19 - 26)) (by norm144) (actsP_mul t19_minus (actsP_sub (actsP_sub (actsP_pow t19_minus 2) (actsP_mul (ofN 38) d19_minus)) (ofN 26))) (by decide +kernel))

theorem id7 : E144 ((1 + e5) * P144b) = 0 :=
  ext_ev _ (kill _ ((1 + e5) * (t19 ^ 2 + 12)) ((t19 ^ 2 - 16) * (t19 ^ 2 - 64)) (by norm144)
      (actsP_mul (actsP_sub (actsP_pow t19_plus 2) (ofN 16)) (actsP_sub (actsP_pow t19_plus 2) (ofN 64))) (by decide +kernel))
    (kill _ ((t19 ^ 2 - 16) * (t19 ^ 2 - 64) * (t19 ^ 2 + 12)) (1 + e5) (by norm144) (actsP_add one d5_minus)
      (by decide +kernel))

theorem id8 : E144 ((1 - e5) * ((MvPolynomial.C (-144) - P144a) * (MvPolynomial.C 12288 - P144b))) = 0 :=
  ext_ev _
    (kill _ (t5 ^ 2 * (t5 ^ 4 + 16 * t5 ^ 2 - 44) * t19 ^ 2 * (t19 ^ 4 - 68 * t19 ^ 2 + 64))
      (1 - e5) (by norm144) (actsP_sub one d5_plus) (by decide +kernel))
    (kill _ ((1 - e5) * t5 * (t5 ^ 4 + 16 * t5 ^ 2 - 44) * t19 * (t19 ^ 4 - 68 * t19 ^ 2 + 64))
      (t5 * t19) (by norm144) (actsP_mul t5_minus t19_minus) (by decide +kernel))

theorem range_le_of_acts (O : Module.End ℂ SX) {Mp : Matrix (Fin 13) (Fin 13) ℚ}
    {Mm : Matrix (Fin 12) (Fin 12) ℚ} (hp : Acts O plusPiece Mp) (hm : Acts O minusPiece Mm)
    (Up : Matrix (Fin 13) (Fin 4) ℚ) (Vp : Matrix (Fin 4) (Fin 13) ℚ) (hP : Mp = Up * Vp)
    (Um : Matrix (Fin 12) (Fin 4) ℚ) (Vm : Matrix (Fin 4) (Fin 12) ℚ) (hM : Mm = Um * Vm) :
    finrank ℂ (LinearMap.range O) ≤ 8 := by
  let wp : Fin 4 → SX := fun l => ∑ j, ((Up j l : ℚ) : ℂ) • plusPiece j
  let wm : Fin 4 → SX := fun l => ∑ j, ((Um j l : ℚ) : ℂ) • minusPiece j
  have hpi : ∀ i, O (plusPiece i) = ∑ l, ((Vp l i : ℚ) : ℂ) • wp l := by
    intro i
    rw [hp i, hP]
    simp only [wp, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hmi : ∀ i, O (minusPiece i) = ∑ l, ((Vm l i : ℚ) : ℂ) • wm l := by
    intro i
    rw [hm i, hM]
    simp only [wm, Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hle : LinearMap.range O ≤ Submodule.span ℂ (Set.range wp) ⊔ Submodule.span ℂ (Set.range wm) := by
    rw [LinearMap.range_eq_map, ← sup_W, Submodule.map_sup]
    apply sup_le_sup
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, hpi]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, hmi]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ (Set.range wp))
    (Submodule.span ℂ (Set.range wm))
  have h3 : finrank ℂ (Submodule.span ℂ (Set.range wp)) ≤ 4 := by
    have h := finrank_range_le_card (R := ℂ) wp
    rw [Fintype.card_fin] at h
    exact h
  have h4 : finrank ℂ (Submodule.span ℂ (Set.range wm)) ≤ 4 := by
    have h := finrank_range_le_card (R := ℂ) wm
    rw [Fintype.card_fin] at h
    exact h
  omega

theorem plusP_eq : ActsP P144a plusPiece
    (((Plus.T5 ^ 2 - ((4 : ℕ) : Matrix (Fin 13) (Fin 13) ℚ)) * (Plus.T5 ^ 2 + ((2 : ℕ) : Matrix (Fin 13) (Fin 13) ℚ))) *
      (Plus.T5 ^ 2 + ((18 : ℕ) : Matrix (Fin 13) (Fin 13) ℚ))) :=
  (actsP_mul (actsP_mul (actsP_sub (actsP_pow t5_plus 2) (ofN 4)) (actsP_add (actsP_pow t5_plus 2) (ofN 2))) (actsP_add (actsP_pow t5_plus 2) (ofN 18)))

theorem minusP_eq : ActsP P144a minusPiece
    (((Minus.T5 ^ 2 - ((4 : ℕ) : Matrix (Fin 12) (Fin 12) ℚ)) * (Minus.T5 ^ 2 + ((2 : ℕ) : Matrix (Fin 12) (Fin 12) ℚ))) *
      (Minus.T5 ^ 2 + ((18 : ℕ) : Matrix (Fin 12) (Fin 12) ℚ))) :=
  (actsP_mul (actsP_mul (actsP_sub (actsP_pow t5_minus 2) (ofN 4)) (actsP_add (actsP_pow t5_minus 2) (ofN 2))) (actsP_add (actsP_pow t5_minus 2) (ofN 18)))

theorem rank144 : finrank ℂ (LinearMap.range (E144 P144a)) ≤ 8 := by
  have h := range_le_of_acts (ev P144a) plusP_eq minusP_eq PlusU PlusV (by decide +kernel)
    MinusU MinusV (by decide +kernel)
  let e := DiamondCompare.identify 144 Da
  have hev : ev P144a = e.toLinearMap ∘ₗ (E144 P144a) ∘ₗ e.symm.toLinearMap := rfl
  rw [hev, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ e.symm.range,
    LinearEquiv.finrank_map_eq] at h
  exact h

/-- **Worker 3's premise `Cusp144min` holds.** -/
theorem cusp144min : Cusp144min :=
  ⟨id1, id2, id3, id4, id5, id6, id7, id8, rank144⟩

open Paper60.Arithmetic Paper60.Forget in
/-- **Row 40 (N = 144), Lemma 8.2(b): unconditional.** -/
theorem descent_144 {κ : CyclotomicField 144 ℚ →ₐ[ℚ] AlgebraicClosure ℚ}
    (R : RationalCurve 144 Paper60.NearHurwitzWork.L144.D144 κ) (S : RationalCurve 144 ⊤ κ)
    (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) : DescentConclusion D144_lt_top.le R S ι :=
  descent_144_of_min R S ι cusp144min

open Paper60.Arithmetic in
/-- **Row 40 (N = 144): all automorphisms are modular (unconditional).** -/
theorem modular_144 (κ : CyclotomicField 144 ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
    (R : RationalCurve 144 Paper60.NearHurwitzWork.L144.D144 κ) (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u :=
  modular_144_of_min κ R ι cusp144min

end

end Paper60.Lemma82.Cusp144

#print axioms Paper60.Lemma82.Cusp144.cusp144min
#print axioms Paper60.Lemma82.Cusp144.descent_144
#print axioms Paper60.Lemma82.Cusp144.modular_144
