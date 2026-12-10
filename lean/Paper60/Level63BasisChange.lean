import Paper60.Level63EtaJetData
import Paper60.Level63CanonicalQExpansion

/-! Recovery of the echelon Fourier coordinates from seven eta quotients and
the residue-zero and residue-one parts of the first quotient modulo three. -/
namespace Paper60.Level63.CanonicalQExpansion

/-- The numerators of the inverse change of basis, with a common denominator. -/
def basisNumerator : Fin 9 → Fin 9 → ℤ :=
  ![![24, 24, 24, -36, 0, -12, 0, 0, -36],
  ![0, 0, 0, 0, 12, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 12, 0],
  ![12, 12, 12, -39, 3, -13, 1, 0, -18],
  ![0, -6, 0, -6, 6, 0, 0, 0, 0],
  ![12, 12, 12, -33, -3, -11, -1, 0, -18],
  ![-6, -6, 0, 0, 6, 0, 0, 6, 6],
  ![6, 6, 6, -18, 0, -6, 0, 0, -12],
  ![-6, -6, 0, -12, 6, 0, 0, 6, 6]]

def basisDenominator : ℤ := 12

def candidateJets (i : Fin 9) (n : Fin 65) : ℤ :=
  if h : i.val < 7 then etaJets ⟨i.val, h⟩ n
  else if n.val % 3 = i.val - 7 then etaJets 0 n else 0

/-- The change of basis recovers all nine archived q-expansions through q⁶⁴. -/
theorem basis_change_jets : ∀ (i : Fin 9) (n : Fin 65),
    ∑ k, basisNumerator i k * candidateJets k n = basisDenominator * jets i n := by
  decide +kernel

end Paper60.Level63.CanonicalQExpansion
