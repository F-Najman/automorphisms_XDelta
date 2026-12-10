import Mathlib
import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient

/-! # Stage Hecke510: computable data on `Γ₀(51)` (kernel-checked)

* `quots`: 37 weight-two eta quotients `∏_{δ ∣ 51} η(δτ)^{r_δ}` (trivial character, positive
  order at the three cusps other than `∞`, pole of order at most `32` at `∞`).
* `coefF`, `coefG`: rational combinations. They were found by an (unverified) rational solve
  in `Search2.lean`; only the identities below are used.
* `f17L`: the coefficients `a₀, …, a₈₄` of the weight-two newform of level 17 (elliptic curve
  `17a`), as a literal list. It is only used as a *target*: `form_prop` proves that the jets of
  `Σ coefF·η_e` and `Σ coefG·η_e` are `q³²·Σ a_n qⁿ` and `q³²·Σ a_n q³ⁿ` through `q⁸⁴`.
  Nothing is assumed about `f17L`; the Hecke relations `hecke_f17`, `hecke_g` are checked on it.

All checks are `decide +kernel` on the definitions (no `native_decide`). -/

namespace Paper60.CharacterHeckeWork.Hecke510

open PowerSeries

/-- Truncation length: coefficients `0, …, 116` of the shifted series, i.e. `q⁻³² … q⁸⁴`. -/
def L : ℕ := 117

theorem L_eq : L = 117 := rfl

/-- The pole bound / shift. -/
def P : ℕ := 32

abbrev Jet := List ℤ

def addJ : Jet → Jet → Jet
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addJ a b

def negJ (a : Jet) : Jet := a.map (fun x ↦ -x)

def shiftJ (s : ℕ) (a : Jet) : Jet := if L ≤ s then [] else (List.replicate s 0 ++ a).take L

def pentIdx : List ℤ := (List.range 17).map (fun i ↦ (i : ℤ) - 8)

def sgnTerm (k : ℤ) (a : Jet) : Jet := if k % 2 = 0 then a else negJ a

/-- Multiplication by the expanded pentagonal series `∏ (1 - q^{d n})`, truncated. -/
def sparseMul (d : ℕ) (a : Jet) : Jet :=
  pentIdx.foldr (fun k acc ↦ addJ (sgnTerm k (shiftJ (d * pentagonal k) a)) acc) []

/-- Truncating addition (length of the first argument). -/
def addT : Jet → Jet → Jet
  | [], _ => []
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addT a b

/-- Division by `1 - q^m` (unverified helper; its output is checked by `sparseMul`). -/
def invOneSub (m : ℕ) : ℕ → Jet → Jet
  | 0, a => a
  | fuel + 1, a => match a with
    | [] => []
    | _ => a.take m ++ invOneSub m fuel (addT (a.drop m) (a.take m))

/-- Division by the expanded Euler function (unverified helper). -/
def invEuler (d : ℕ) (a : Jet) : Jet :=
  (List.range ((L - 1) / d)).foldl (fun acc n ↦ invOneSub (d * (n + 1)) L acc) a

def D51 : List ℕ := [1, 3, 17, 51]

def steps (e : List ℤ) : List (ℕ × Bool) :=
  (D51.zip e).flatMap (fun p ↦ List.replicate p.2.natAbs (p.1, decide (0 ≤ p.2)))

/-- `24 · ord_∞` of an exponent vector. -/
def ord24 (e : List ℤ) : ℤ := ((D51.zip e).map (fun p ↦ (p.1 : ℤ) * p.2)).sum

/-- Initial exponent of the shifted series `q³² · η_e`. -/
def ordA (e : List ℤ) : ℕ := (ord24 e / 24 + 32).toNat

def mono (a : ℕ) : Jet := (List.range L).map (fun n ↦ if n = a then 1 else 0)

def run : List (ℕ × Bool) → Jet → Jet
  | [], a => a
  | (d, true) :: ds, a => run ds (sparseMul d a)
  | (d, false) :: ds, a => run ds (invEuler d a)

def chk : List (ℕ × Bool) → Jet → Bool
  | [], _ => true
  | (d, true) :: ds, a => (d != 0) && chk ds (sparseMul d a)
  | (d, false) :: ds, a => (d != 0) && (sparseMul d (invEuler d a) == a) && chk ds (invEuler d a)

def jetOf (e : List ℤ) : Jet := run (steps e) (mono (ordA e))

def addQ : List ℚ → List ℚ → List ℚ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => (x + y) :: addQ a b

/-- Coefficient list of `q³² · Σ c η_e`. -/
def formJ (ts : List (ℚ × List ℤ)) : List ℚ :=
  ts.foldr (fun t acc ↦ addQ ((jetOf t.2).map (fun x : ℤ ↦ t.1 * (x : ℚ))) acc) []

/-! ### The data -/

/-- `a₀, …, a₈₄` of the newform of level 17 (target list only). -/
def f17L : List ℤ := [0, 1, -1, 0, -1, -2, 0, 4, 3, -3, 2, 0, 0, -2, -4, 0, -1, 1, 3, -4, 2, 0, 0,
  4, 0, -1, 2, 0, -4, 6, 0, 4, -5, 0, -1, -8, 3, -2, 4, 0, -6, -6, 0, 4, 0, 6, -4, 0, 0, 9, 1, 0, 2,
  6, 0, 0, 12, 0, -6, -12, 0, -10, -4, -12, 7, 4, 0, 4, -1, 0, 8, -4, -9, -6, 2, 0, 4, 0, 0, 12, 2,
  9, 6, -4, 0]

/-- The coefficients of `f₁₇(3τ)`. -/
def gL : List ℤ := (List.range 85).map fun m ↦ if m % 3 = 0 then f17L.getD (m / 3) 0 else 0

def quots : List (List ℤ) := [[-1, 3, 11, -9], [-4, 12, 14, -18], [0, 2, 6, -4], [-1, 3, 23, -21],
  [-3, 11, 9, -13], [1, 1, 1, 1], [0, 2, 18, -16], [-2, 10, 4, -8], [-5, 19, 7, -17],
  [1, 1, 13, -11], [-2, 10, 16, -20], [2, 0, 8, -6], [1, 1, 25, -23], [-1, 9, 11, -15],
  [0, 8, 6, -10], [-3, 17, 9, -19], [1, 7, 13, -17], [2, 6, 8, -12], [3, 5, 3, -7],
  [0, 14, 6, -16], [3, 5, 15, -19], [4, 4, 10, -14], [5, 3, 5, -9], [2, 12, 8, -18],
  [5, 3, 17, -21], [6, 2, 12, -16], [7, 1, 7, -11], [8, 0, 2, -6], [5, 9, 5, -15],
  [8, 0, 14, -18], [9, -1, 9, -13], [10, -2, 4, -8], [7, 7, 7, -17], [10, -2, 16, -20],
  [12, 2, 6, -16], [14, 0, 8, -18], [17, -3, 5, -15]]

def coefF : List ℚ := [-3848558141/99701280, 226385773/28813669920, 418293571/8308440,
  205327397/2691934560, -449322659/600284790, 114835919/11077920, -419146951/448655760,
  20488037/57169980, -189116951/54425820960, -6471795907/897311520, -811178299/259323029280,
  -406123/474768, 34415/12818736, -35450021/800379720, 208835899/533586480, -1401/7713410,
  2908517/847460880, 1962633091/1600759440, 126277469/282486960, 55342387/4802278320,
  192285299/5402563110, -24855959/60028479, 263287091/2881366992, -1060573/1029059640,
  430001/2646153360, -131795579/14406834960, -19419277/4802278320, 143009039/28813669920,
  143009039/28813669920, 59672653/55569220560, -118130323/7627147920, -812504141/259323029280,
  729164269/259323029280, -13375/463076838, -19135595/73474858296, 172123/8996921424,
  -3969199/777969087840]

def coefG : List ℚ := [-164272512377/2916262440, 164284513457/14327597367720,
  16835472912911/264407794560, 2811864697/22309407666, -6525291707659/5877988663680,
  49756126519/8135624448, -88374200479/79322338368, 5560118800199/10916264661120,
  -1090359871907/199851614565120, -83987225129/10368933120, -2843936889457/458483115767040,
  643119587/6665742720, 18379/6409368, -363451358323/7163798683860,
  1950953897831/4245214034880, -64301/555365520, -1018507165883/229241557883520,
  12796851582755/7641385262784, 2792198162611/5877988663680, 20870088540863/1299035494673280,
  2430110094413/45848311576704, -26203898057873/45848311576704, 1749158183333/14327597367720,
  -54665247709/32748793983360, 25777/294017040, -150647257847/28655194735440,
  -1881623437669/229241557883520, 9138494063/5731038947088, 32723016479/5731038947088,
  84749849903/73684786462560, -788866334621/45848311576704, -166064560813/91696623153408,
  1825074175553/458483115767040, -208001809/10916264661120, -643922729363/1948553242009920,
  7025/249914484, -1399291042/274015299657645]

def termsF : List (ℚ × List ℤ) := coefF.zip quots

def termsG : List (ℚ × List ℤ) := coefG.zip quots

/-- Target jet for `F`: `q³² · Σ_{n ≤ 84} a_n qⁿ`. -/
def tF : List ℚ := List.replicate 32 0 ++ f17L.map (fun x : ℤ ↦ (x : ℚ))

/-- Target jet for `G`: `q³² · Σ_{n ≤ 84} a_{n/3} qⁿ`. -/
def tG : List ℚ := List.replicate 32 0 ++ gL.map (fun x : ℤ ↦ (x : ℚ))

/-! ### Per-term conditions -/

/-- `r_δ` for an exponent list indexed by `D51`. -/
def rOf (e : List ℤ) (δ : ℕ) : ℤ := e.getD (D51.idxOf δ) 0

/-- Weight two, the two Ligozat congruences, positive order at every cusp other than `∞`,
trivial character (parity at `3` and `17`), and the shift relation for `ordA`. -/
def GoodP (e : List ℤ) : Prop :=
  e.length = 4 ∧ (∑ δ ∈ (51 : ℕ).divisors, rOf e δ = 2 * 2) ∧
  ((24 : ℤ) ∣ ∑ δ ∈ (51 : ℕ).divisors, (δ : ℤ) * rOf e δ) ∧
  ((24 : ℤ) ∣ ∑ δ ∈ (51 : ℕ).divisors, ((51 / δ : ℕ) : ℤ) * rOf e δ) ∧
  (∀ d ∈ (51 : ℕ).divisors, d ≠ 51 → 0 < TauCeti.ModularForm.etaQuotientOrder 51 (rOf e) d) ∧
  (rOf e 3 + rOf e 51) % 2 = 0 ∧
  (rOf e 17 + rOf e 51) % 2 = 0 ∧
  ∑ δ ∈ (51 : ℕ).divisors, (δ : ℤ) * rOf e δ + 768 = 24 * (ordA e : ℤ)

instance (e : List ℤ) : Decidable (GoodP e) := by unfold GoodP; infer_instance

def TermOK (e : List ℤ) : Prop := GoodP e ∧ chk (steps e) (mono (ordA e)) = true

instance (e : List ℤ) : Decidable (TermOK e) := by unfold TermOK; infer_instance

def AllTermProp : Prop := ∀ e ∈ quots, TermOK e

instance : Decidable AllTermProp := by unfold AllTermProp; infer_instance

/-- The Hecke relation `a_{7n} + [7 ∣ n]·7·a_{n/7} = 4 a_n` through the Sturm bound `12`. -/
def HeckeList (a : List ℤ) : Prop :=
  ∀ n : Fin 13, a.getD (7 * n) 0 + (if 7 ∣ (n : ℕ) then 7 * a.getD (n / 7) 0 else 0) =
    4 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeList a) := by unfold HeckeList; infer_instance

/-! ### Kernel-checked arithmetic -/

set_option maxHeartbeats 0 in
/-- Every eta quotient used satisfies `GoodP`, and its Laurent jet is certified (`chk`). -/
theorem allTerm_prop : AllTermProp := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- The two combinations have the target jets (in particular the principal parts cancel). -/
theorem form_prop : formJ termsF = tF ∧ formJ termsG = tG := by
  decide +kernel

theorem hecke_f17 : HeckeList f17L := by decide +kernel

theorem hecke_g : HeckeList gL := by decide +kernel

theorem tF_zero : ∀ j : Fin 33, tF.getD j 0 = 0 := by decide +kernel

theorem tG_zero : ∀ j : Fin 33, tG.getD j 0 = 0 := by decide +kernel

end Paper60.CharacterHeckeWork.Hecke510
