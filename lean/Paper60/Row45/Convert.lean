import Paper60.Row45.QNet
import Paper60.Row45.ZNetBound

/-! # From the coordinates (x, y, z, u, v) to (Z₀, Z₁, Z₂, u, v)

`Z_r = r (x + r y + 2 r² z)` for `r = 1, ω, ω²`, so `Z = Pt (x, y, z, u, v)`. The relation
`Z_r² = r² u² - 2uv + 5 r v²` (`rotated_relation`) says that the Gram matrix of a member of the
Z-net is a member of the original net: `Ptᵀ (znet t) Pt = qnet (Mt t)` with the Vandermonde
matrix `Mt`. Both changes have explicit inverses. A projective action preserving the original
net therefore conjugates to one preserving the Z-net. -/

namespace Paper60.Row45
open Matrix
set_option autoImplicit false

noncomputable section

def Pt : M5 := !![1,1,2,0,0; ω,ω^2,2,0,0; ω^2,ω,2,0,0; 0,0,0,1,0; 0,0,0,0,1]
def Pq : M5 := !![1/3,ω^2/3,ω/3,0,0; 1/3,ω/3,ω^2/3,0,0; 1/6,1/6,1/6,0,0; 0,0,0,1,0; 0,0,0,0,1]
def Mt : M3 := !![1,ω^2,ω; 1,1,1; 1,ω,ω^2]
def Mq : M3 := !![1/3,1/3,1/3; ω/3,1/3,ω^2/3; ω^2/3,1/3,ω/3]

private theorem hω4 : ω ^ 4 = ω := by linear_combination ω * ω_cube

private theorem hω2 : ω ^ 2 = -1 - ω := by linear_combination ω_sq

set_option maxHeartbeats 2000000 in
theorem Pt_mul_Pq : Pt * Pq = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pt, Pq] <;> ring_nf <;>
    simp only [hω4, ω_cube, hω2] <;> ring

set_option maxHeartbeats 2000000 in
theorem Pq_mul_Pt : Pq * Pt = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pt, Pq] <;> ring_nf <;>
    simp only [hω4, ω_cube, hω2] <;> ring

set_option maxHeartbeats 2000000 in
theorem Mt_mul_Mq : Mt * Mq = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mt, Mq] <;> ring_nf <;>
    simp only [hω4, ω_cube, hω2] <;> ring

set_option maxHeartbeats 2000000 in
theorem Mq_mul_Mt : Mq * Mt = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mt, Mq] <;> ring_nf <;>
    simp only [hω4, ω_cube, hω2] <;> ring

set_option maxHeartbeats 4000000 in
/-- The Gram matrices of the Z-net are the members of the original net. -/
theorem conj_net (t : V3) : Ptᵀ * znet t * Pt = qnet (Mt *ᵥ t) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Pt, Mt, net, qnet, H₁, H₂, H₃, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring_nf <;> simp only [hω4, ω_cube, hω2] <;> ring

/-- An action preserving the original net conjugates to one preserving the Z-net. -/
theorem znet_of_qnet {A : M5} {B : M3} (hA : ∀ t : V3, Aᵀ * qnet t * A = qnet (B *ᵥ t))
    (t : V3) : (Pt * A * Pq)ᵀ * znet t * (Pt * A * Pq) = znet ((Mq * B * Mt) *ᵥ t) := by
  have hz (s : V3) : znet s = Pqᵀ * (Ptᵀ * znet s * Pt) * Pq := by
    rw [show Pqᵀ * (Ptᵀ * znet s * Pt) * Pq = (Pt * Pq)ᵀ * znet s * (Pt * Pq) by
      simp only [transpose_mul, Matrix.mul_assoc], Pt_mul_Pq, transpose_one, Matrix.one_mul,
      Matrix.mul_one]
  calc (Pt * A * Pq)ᵀ * znet t * (Pt * A * Pq)
      = Pqᵀ * (Aᵀ * (Ptᵀ * znet t * Pt) * A) * Pq := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = Pqᵀ * qnet (B *ᵥ (Mt *ᵥ t)) * Pq := by rw [conj_net, hA]
    _ = Pqᵀ * (Ptᵀ * znet ((Mq * B * Mt) *ᵥ t) * Pt) * Pq := by
        rw [conj_net, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Mt_mul_Mq, Matrix.one_mul]
    _ = _ := (hz _).symm

theorem det_conj (A : M5) : (Pt * A * Pq).det = A.det := by
  have h := congrArg Matrix.det Pt_mul_Pq
  rw [det_mul, det_one] at h
  rw [det_mul, det_mul]
  linear_combination A.det * h

theorem det_conj3 (B : M3) : (Mq * B * Mt).det = B.det := by
  have h := congrArg Matrix.det Mq_mul_Mt
  rw [det_mul, det_one] at h
  rw [det_mul, det_mul]
  linear_combination B.det * h

theorem conj_injective {A A' : M5} {u : ℂ} (h : Pt * A * Pq = u • (Pt * A' * Pq)) :
    A = u • A' := by
  have h' := congrArg (fun M : M5 => Pq * M * Pt) h
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, Pq_mul_Pt,
    Matrix.one_mul] at h'
  simpa only [Matrix.mul_assoc, Pq_mul_Pt, Matrix.mul_one] using h'

end
end Paper60.Row45
