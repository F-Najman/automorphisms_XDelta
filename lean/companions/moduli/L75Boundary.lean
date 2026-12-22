import L75Series

/-! For a cusp represented by a matrix with first column (x,y), put d = gcd(y,75).
For a fixed character a, the four raised Eisenstein series have constants of the
form Xⱼ(d) A + Yⱼ(d) B. We do not have to evaluate A or B. -/
set_option autoImplicit false
namespace Paper60.Lemma82.Chart75
open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
  TauCeti.EisensteinSeries DirichletCharacter ModularForm
open scoped MatrixGroups ModularForm

local notation "emb" => GaussianInt.toComplex
private theorem raw (a : Fin 3) (γ : SL(2, ℤ)) :
    ∃ U V : ℂ, ∀ j : Fin 4,
      let t := level a j
      let g := Int.gcd (γ 1 0) t
      constantTermAt γ (E a j) =
        (g : ℂ) / t * ((if (p a : ℤ) ∣ γ 1 0 / g then
          (ch a)⁻¹ (((t : ℤ) * γ 0 0 / g : ℤ) : ZMod (p a)) else 0) * U +
          ch a ((γ 1 0 / g : ℤ) : ZMod (p a)) * V) := by
  let φ := ch a
  let r := (2 * (-2 * Real.pi * Complex.I) / (p a) * gaussSum φ⁻¹ ZMod.stdAddChar)⁻¹
  let F (χ : DirichletCharacter ℂ (p a)) := ((1 : ℂ) * p a)⁻¹ *
    ∑ j : ZMod (1 * p a), χ (j.val : ZMod (p a)) *
      (Real.pi * Complex.cot (Real.pi * (j.val / ((1 : ℂ) * p a))))
  exact ⟨30 * r * F φ⁻¹, -(30 * r * (gaussSum (1 : DirichletCharacter ℂ 1)
    ZMod.stdAddChar * gaussSum φ⁻¹ ZMod.stdAddChar / (p a)) * F φ), by
    intro j
    dsimp only
    rw [E, normalizedCharE1MFRaise_eq_smul, map_smul, map_smul,
      constantTermAt_charE1MFRaise _ _ isPrimitive_one_level_one (prim a)]
    simp only [smul_eq_mul, Nat.cast_one, one_dvd, ↓reduceIte, Int.ediv_one,
      inv_one, MulChar.one_apply (isUnit_of_subsingleton _), one_mul, mul_one, r, F, φ]
    ring⟩

private theorem gcd_level (y : ℤ) {t : ℕ} (ht : t ∣ 75) :
    Int.gcd y t = Nat.gcd (Int.gcd y 75) t := by
  simp only [Int.gcd_eq_natAbs, Int.natAbs_natCast, show (75 : ℤ).natAbs = 75 from rfl]
  rw [Nat.gcd_assoc, Nat.gcd_eq_right ht]

private theorem divides_gcd (y : ℤ) {m t : ℕ} (ht : t * m ∣ 75) :
    (m : ℤ) ∣ y / Int.gcd y t ↔ m ∣ Int.gcd y 75 / Int.gcd y t := by
  have ht' : t ∣ 75 := (dvd_mul_right t m).trans ht
  have hg : Int.gcd y t ∣ Int.gcd y 75 := by
    rw [gcd_level y ht']
    exact Nat.gcd_dvd_left _ _
  have h : Int.gcd y t * m ∣ 75 :=
    (Nat.mul_dvd_mul_right (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right y t)) m).trans ht
  rw [Int.dvd_ediv_iff_mul_dvd (Int.gcd_dvd_left _ _),
    Nat.dvd_div_iff_mul_dvd hg, ← Int.natCast_mul]
  constructor
  · intro e; exact Int.dvd_gcd e (by exact_mod_cast h)
  · intro e; exact (Int.natCast_dvd_natCast.mpr e).trans (Int.gcd_dvd_left _ _)

private theorem div_first (x : ℤ) {g t : ℕ} (h : g ∣ t) :
    (t : ℤ) * x / g = ((t / g : ℕ) : ℤ) * x := by
  rw [Int.natCast_div, mul_comm, Int.mul_ediv_assoc x (Int.natCast_dvd_natCast.mpr h), mul_comm]

private theorem div_second (y : ℤ) {g : ℕ} (h : g ∣ Int.gcd y 75) :
    y / g = ((Int.gcd y 75 / g : ℕ) : ℤ) * (y / Int.gcd y 75) := by
  have hd : (Int.gcd y 75 : ℤ) ∣ y := Int.gcd_dvd_left _ _
  rw [Int.natCast_div, mul_comm, ← Int.mul_ediv_assoc _ (Int.natCast_dvd_natCast.mpr h),
    Int.ediv_mul_cancel hd]

theorem inv_chi (a : Fin 3) : (chi a)⁻¹ = chi a ^ 3 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ']
  ext x : 1
  rw [MulChar.pow_apply' _ (by norm_num : (4 : ℕ) ≠ 0)]
  rw [MulChar.one_apply (Units.isUnit x)]
  exact (by decide +kernel : ∀ b : Fin 3, ∀ z : ZMod (p b), IsUnit z → (chi b z)^4 = 1) a x (Units.isUnit x)

def Kx (a : Fin 3) (j : Fin 4) (d : ℕ) : GaussianInt :=
  let t := level a j
  let g := Nat.gcd d t
  ((75 / t * g : ℕ) : GaussianInt) *
    (if p a ∣ d / g then (chi a ((t / g : ℕ) : ZMod (p a))) ^ 3 else 0)

def Ky (a : Fin 3) (j : Fin 4) (d : ℕ) : GaussianInt :=
  let t := level a j
  let g := Nat.gcd d t
  ((75 / t * g : ℕ) : GaussianInt) * chi a ((d / g : ℕ) : ZMod (p a))

theorem boundary (a : Fin 3) (γ : SL(2, ℤ)) :
    ∃ X Y : ℂ, ∀ j : Fin 4,
      let d := Int.gcd (γ 1 0) 75
      constantTermAt γ (E a j) = emb (Kx a j d) * X + emb (Ky a j d) * Y := by
  obtain ⟨U,V,h⟩ := raw a γ
  let d := Int.gcd (γ 1 0) 75
  refine ⟨(ch a)⁻¹ (γ 0 0 : ZMod (p a)) * U / 75,
    ch a ((γ 1 0 / d : ℤ) : ZMod (p a)) * V / 75, ?_⟩
  intro j
  have ht : level a j * p a ∣ 75 := by simpa using divides a j
  have ht' := (dvd_mul_right (level a j) _).trans ht
  have ht0 : (level a j : ℂ) ≠ 0 := by exact_mod_cast (by decide : ∀ b k, level b k ≠ 0) a j
  have hg : Int.gcd (γ 1 0) (level a j) ∣ level a j :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have he : Int.gcd (γ 1 0) (level a j) ∣ d :=
    (gcd_level _ ht').symm ▸ Nat.gcd_dvd_left d (level a j)
  dsimp only [Kx,Ky]
  rw [h]
  simp only [divides_gcd _ ht]
  rw [div_first _ hg, div_second _ he, gcd_level _ ht']
  simp only [Int.cast_mul, Int.cast_natCast, map_mul, map_natCast, Nat.cast_mul,
    Nat.cast_div ht' ht0, Nat.cast_ofNat, apply_ite emb, map_zero, d]
  split <;> simp only [ch, MulChar.ringHomComp_inv, MulChar.ringHomComp_apply, inv_chi, MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0)] <;> ring

end Paper60.Lemma82.Chart75
