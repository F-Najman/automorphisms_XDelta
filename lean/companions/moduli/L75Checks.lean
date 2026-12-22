import L75Boundary
import L75Samples
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace Paper60.Lemma82.Chart75

def total (r : Fin 15) (A B : Fin 4 → GaussianInt) : GaussianInt :=
  ∑ j, ∑ k, weights r j k * (A j * B k)

def conv (a b : Fin 3) (j k : Fin 4) (n : ℕ) : GaussianInt :=
  ∑ v ∈ Finset.HasAntidiagonal.antidiagonal n, series a j v.1 * series b k v.2

def coef (r : Fin 15) (n : ℕ) : GaussianInt :=
  ∑ j, ∑ k, weights r j k * conv (lhsId r) (rhsId r) j k n

def U (a : Fin 3) (d : ℕ) := fun j => Kx a j d
def V (a : Fin 3) (d : ℕ) := fun j => Ky a j d

def Valid (r : Fin 15) (d : ℕ) : Prop :=
  let a := lhsId r
  let b := rhsId r
  total r (U a d) (U b d) = 0 ∧ total r (V a d) (V b d) = 0 ∧
  ((total r (U a d) (V b d) = 0 ∧ total r (V a d) (U b d) = 0) ∨
    (a = b ∧ total r (U a d) (V b d) + total r (V a d) (U b d) = 0))

instance (r : Fin 15) (d : ℕ) : Decidable (Valid r d) := by
  unfold Valid
  dsimp only
  infer_instance

theorem boundaries : ∀ r : Fin 15, ∀ d ∈ Nat.divisors 75, Valid r d := by decide +kernel


end Paper60.Lemma82.Chart75
