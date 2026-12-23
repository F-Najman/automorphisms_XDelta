import Paper60.Hecke127Work.Semisimple

/-! # The sextic annihilating Frobenius at 127

The computation inside `HeckeAt127.semisimple_of_hecke127`, stated separately. If F and H commute,
F² − HF + 127 = 0 and H(H − 8)(H + 16) = 0, then F is annihilated by
(X² + 127)(X² − 8X + 127)(X² + 16X + 127). -/

namespace Paper60.Level63.Hecke127Descent

open Polynomial HeckeAt127

/-- The separable sextic annihilates F. -/
theorem aeval_sextic_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F H : Module.End K V) (hFH : Commute F H)
    (hq : F ^ 2 - H * F + 127 = 0) (hc : H * (H - 8) * (H + 16) = 0) :
    aeval F (sextic K) = 0 := by
  have e0 : F ^ 2 + 127 = H * F := by
    rw [← sub_eq_zero, ← hq]
    abel
  have e8 : F ^ 2 - 8 * F + 127 = (H - 8) * F := by
    rw [sub_mul, ← e0]
    abel
  have e16 : F ^ 2 + 16 * F + 127 = (H + 16) * F := by
    rw [add_mul, ← e0]
    abel
  have c8 : Commute F (H - 8) := hFH.sub_right (Commute.ofNat_right F 8)
  have c16 : Commute (F * F) (H + 16) :=
    (hFH.add_right (Commute.ofNat_right F 16)).mul_left (hFH.add_right (Commute.ofNat_right F 16))
  simp only [sextic, map_mul, map_add, map_sub, aeval_X_pow, aeval_X, map_ofNat]
  rw [e0, e8, e16]
  calc H * F * ((H - 8) * F) * ((H + 16) * F)
      = H * (F * (H - 8)) * F * ((H + 16) * F) := by simp only [mul_assoc]
    _ = H * ((H - 8) * F) * F * ((H + 16) * F) := by rw [c8.eq]
    _ = H * (H - 8) * ((F * F) * (H + 16)) * F := by simp only [mul_assoc]
    _ = H * (H - 8) * ((H + 16) * (F * F)) * F := by rw [c16.eq]
    _ = H * (H - 8) * (H + 16) * (F * F * F) := by simp only [mul_assoc]
    _ = 0 := by rw [hc, zero_mul]

end Paper60.Level63.Hecke127Descent
