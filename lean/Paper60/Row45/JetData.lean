import Paper60.NearHurwitzWork.Level45

/-! Generated with verify.py --lean. The five lists still have to be
identified with the Fourier coefficients of actual cusp forms. -/

namespace Paper60.Row45
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8000

def jet : Fin 5 → Fin 49 → ℤ :=
  ![![0, 1, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, -1, 0, 0, 4, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -10, 0, 0, 3, 0, 0, 4, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 1, 0, 0, 3, 0, 0, -4, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 0, 0, 0, 0, 2, 0, 0, -2, 0, 0, -5, 0, 0, 0, 0, 0, -4, 0, 0, 10, 0, 0, 4, 0, 0, 8, 0], ![0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 0, -1, 0, 0, -4, 0, 0, 1, 0, 0, -2, 0, 0, 0, 0, 0, -1, 0, 0, -1], ![0, 1, 0, 0, -3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, -1, 0, 0, -4, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, 8, 0, 0, 10, 0, 0, 0, 0, 0, -5, 0, 0, 0, 0, 0, -20, 0, 0], ![0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 3, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0]]

def pairs : Fin 12 → Fin 5 × Fin 5 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4)]

def prodJet (i j : Fin 5) (n : Fin 49) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n.val,
    jet i (Fin.ofNat 49 p.1) * jet j (Fin.ofNat 49 p.2)

def rel {M : Type*} [AddCommGroup M] (p : Fin 5 → Fin 5 → M) : Fin 3 → M :=
  ![p 0 0 + 4 • p 1 2 - p 3 3, p 0 1 + 2 • p 2 2 + p 3 4,
    p 1 1 + 4 • p 0 2 - 5 • p 4 4]

private theorem rel0 : ∀ n : Fin 49, rel (fun i j => prodJet i j n) 0 = 0 := by
  decide +kernel

private theorem rel1 : ∀ n : Fin 49, rel (fun i j => prodJet i j n) 1 = 0 := by
  decide +kernel

private theorem rel2 : ∀ n : Fin 49, rel (fun i j => prodJet i j n) 2 = 0 := by
  decide +kernel

theorem rel_jet : ∀ q (n : Fin 49), rel (fun i j => prodJet i j n) q = 0 := by
  intro q
  fin_cases q
  · exact rel0
  · exact rel1
  · exact rel2

def secSample : Fin 5 → Fin 49 := ![1, 2, 3, 4, 8]
def secInv : Fin 5 → Fin 5 → ℤ :=
  ![![3, 0, 0, -1, 0], ![0, 1, 0, 0, 3], ![0, 0, 2, 0, 0], ![1, 0, 0, -1, 0], ![0, 1, 0, 0, 1]]

theorem secCheck : ∀ i j, ∑ k, jet i (secSample k) * secInv k j =
    if i = j then 2 else 0 := by
  decide +kernel

def prodSample : Fin 12 → Fin 49 := ![2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16]
def prodInv : Fin 12 → Fin 12 → ℤ :=
  ![![50, 0, 0, -30, 0, 0, 100, 0, 0, 0, 0, 80], ![0, 180, 0, 0, 130, 0, 0, -70, 0, 180, 0, 0], ![0, 0, 36, 0, 0, -26, 0, 0, -30, 0, -20, 0], ![20, 0, 0, -20, 0, 0, 50, 0, 0, 0, 0, 30], ![0, 90, 0, 0, 55, 0, 0, -35, 0, 90, 0, 0], ![0, 0, 10, 0, 0, -10, 0, 0, -10, 0, -10, 0], ![10, 0, 0, -10, 0, 0, 20, 0, 0, 0, 0, 0], ![0, 40, 0, 0, 25, 0, 0, -15, 0, 30, 0, 0], ![0, 0, 4, 0, 0, -4, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 10], ![0, 10, 0, 0, 5, 0, 0, -5, 0, 10, 0, 0], ![0, 0, 4, 0, 0, 6, 0, 0, 10, 0, 0, 0]]

theorem prodCheck : ∀ i j, ∑ k, prodJet (pairs i).1 (pairs i).2 (prodSample k) * prodInv k j =
    if i = j then 20 else 0 := by
  decide +kernel

end Paper60.Row45

#print axioms Paper60.Row45.rel_jet
#print axioms Paper60.Row45.secCheck
#print axioms Paper60.Row45.prodCheck
