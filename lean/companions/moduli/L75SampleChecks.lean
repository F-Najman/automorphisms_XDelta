import L75Checks
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 50000
namespace Paper60.Lemma82.Chart75

def nAt (j : Fin 2) (k : Fin 5) : ℕ := (if j = 0 then 1 else 11) * (k.val + 1)

theorem checkRaw : ∀ r j k, coef r (nAt j k) = raw r j k := by decide +kernel

theorem checkTwice : ∀ i j k, beta i ≠ 0 →
    coef (seed i) (2 * nAt j k) = twice (seed i) j k := by decide +kernel

theorem checkHalf : ∀ i j k, 2 ∣ nAt j k →
    coef (seed i) (nAt j k / 2) = raw (seed i) j ⟨k.val / 2, by omega⟩ := by decide +kernel

def sample (i : Fin 17) (j : Fin 2) (k : Fin 5) : GaussianInt :=
  alpha i * raw (seed i) j k + beta i *
    (twice (seed i) j k + if 2 ∣ nAt j k then
      2 * (dia i * raw (seed i) j ⟨k.val / 2, by omega⟩) else 0)

def chart (i k : Fin 17) : GaussianInt := (dia i)^(exponent k) * sample i 0 (place k)

theorem atEleven : ∀ i k, sample i 1 k = (eig i : GaussianInt) * sample i 0 k := by decide +kernel

theorem inverseTest : ∀ i j, ∑ k, chart i k * rightInv k j =
    if i = j then (scale : GaussianInt) else 0 := by decide +kernel

theorem signTest : ∀ i, (sign i = 1 ∧ (eig i = 2 ∨ eig i = -4)) ∨
    (sign i = -1 ∧ eig i = 0) := by decide +kernel

end Paper60.Lemma82.Chart75
