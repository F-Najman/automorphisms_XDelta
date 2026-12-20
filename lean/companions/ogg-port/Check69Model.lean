import Paper60.OpusBases.X69.Forms
import Paper60.OpusBases.W2.All

/-! # The two square roots on the compact analytic X₀(69)

In the basis y of the level 69 forms, use the coordinate order
w, wt, wt², wt³, wv, wtv, wz. Five weight-four identities suffice.
They are checked by Sturm through q^32 and transferred by W2. -/

namespace Paper60.OpusBases.X69.Model

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti TauCeti.ModularForm ModularForm
open UpperHalfPlane TauCeti.RiemannSurface
open Paper60.L21 (Q1)
open scoped MatrixGroups ModularForm UpperHalfPlane BigOperators

noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def rows : Fin 7 → Fin 7 → ℤ :=
  ![![0, 0, 0, 0, 1, -1, -1],
    ![0, 0, 0, 1, -1, 0, -1],
    ![0, 0, 1, -1, 1, -1, 0],
    ![0, 1, -1, 2, -1, 1, -1],
    ![0, 0, 1, -2, -1, 2, -2],
    ![0, 1, -2, 0, 1, -4, 2],
    ![1, 0, 0, 0, 0, 0, 0]]

def sectionForm (i : Fin 7) : CuspForm G 2 :=
  ∑ j, (rows i j : ℂ) • y j

abbrev sectionMF (i : Fin 7) : MF := CuspForm.toModularFormₗ (sectionForm i)

def jet (i : Fin 7) (n : ℕ) : ℤ := ∑ j, rows i j * jy j n

theorem tab (i : Fin 7) : Tab (sectionMF i) (jet i) := by
  intro n hn
  change cf 2 n (sectionMF i) = _
  have hh (j : Fin 7) : cf 2 n (Y' j) = (jy j n : ℂ) := tab_y j n hn
  simp only [sectionMF, sectionForm, map_sum, map_smul, smul_eq_mul, jet]
  unfold Y' at hh
  simp only [hh, Int.cast_sum, Int.cast_mul]

theorem tabProd (i j : Fin 7) :
    Tab ((sectionMF i).mul (sectionMF j)) (conv (jet i) (jet j)) := by
  intro n hn
  simp only [Q1]
  rw [ModularForm.qExpansion_mul one_pos one_mem_G, PowerSeries.coeff_mul, conv]
  push_cast
  apply Finset.sum_congr rfl
  intro p hp
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 := tab i p.1 (by omega)
  have h2 := tab j p.2 (by omega)
  simp only [Q1] at h1 h2
  rw [h1, h2]

theorem sturm4 : sturmLength G 4 = 33 := by
  rw [sturmLength_def, Subgroup.card_quotient_mapGL_eq_index, H_index]
  decide

theorem zero4 {F : ModularForm G 4} (h : ∀ n < 33, cf 4 n F = 0) : F = 0 := by
  apply eq_of_coeff_eq_of_lt_sturmLength _ _
  intro n hn
  rw [sturm4] at hn
  rw [width_one]
  change cf 4 n F = cf 4 n 0
  rw [h n hn, map_zero]

def eval4 (τ : ℍ) : ModularForm G 4 →ₗ[ℂ] ℂ :=
  { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }

theorem eval4_mul (τ : ℍ) (a b : Fin 7) :
    eval4 τ ((sectionMF a).mul (sectionMF b)) = sectionForm a τ * sectionForm b τ := rfl

theorem w_ne : sectionForm 0 ≠ 0 := by
  have hh : cf 2 4 (sectionMF 0) = (jet 0 4 : ℂ) := tab 0 4 (by decide)
  have hv : jet 0 4 = 1 := by decide +kernel
  intro he
  simp [sectionMF, he, hv] at hh

abbrev L := MeromorphicFunction (Analytic.Curve H)

def r (i : Fin 7) : L := W2.rho (sectionForm 0) (sectionForm i)

theorem val_r (i : Fin 7) :
    W2.HasValOn (sectionForm 0) (r i) (fun τ ↦ sectionForm i τ / sectionForm 0 τ) :=
  W2.HasValOn.rho (sectionForm i)

theorem r_zero : r 0 = 1 := W2.rho_self w_ne

local macro "val69" : tactic =>
  `(tactic| repeat' first | with_reducible apply W2.HasValOn.sub |
      with_reducible apply W2.HasValOn.add | with_reducible apply W2.HasValOn.pow |
      with_reducible apply W2.HasValOn.mul | with_reducible apply W2.HasValOn.neg |
      with_reducible apply W2.HasValOn.ofNat | with_reducible apply val_r)

theorem rel0 : r 0 * r 2 - r 1 * r 1 = 0 := by
  have hz : (sectionMF 0).mul (sectionMF 2) - (sectionMF 1).mul (sectionMF 1) = 0 := by
    apply zero4
    intro n hn
    have hc (i j : Fin 7) :
        cf 4 n ((sectionMF i).mul (sectionMF j)) = (conv (jet i) (jet j) n : ℂ) :=
      tabProd i j n (by omega)
    simp only [map_sub, hc]
    have hv : ∀ m < 33, (fun n => conv (jet 0) (jet 2) n -
          conv (jet 1) (jet 1) n) m = (fun _ => (0 : ℤ)) m :=
      of_allRange (by decide +kernel)
    have h := congrArg (Int.cast : ℤ → ℂ) (hv n hn)
    push_cast at h
    linear_combination h
  apply W2.HasValOn.eq_zero w_ne
  · val69
  · intro τ hτ
    have h := congrArg (eval4 τ) hz
    simp only [map_sub, eval4_mul, map_zero] at h
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination h

theorem rel1 : r 0 * r 3 - r 1 * r 2 = 0 := by
  have hz : (sectionMF 0).mul (sectionMF 3) - (sectionMF 1).mul (sectionMF 2) = 0 := by
    apply zero4
    intro n hn
    have hc (i j : Fin 7) :
        cf 4 n ((sectionMF i).mul (sectionMF j)) = (conv (jet i) (jet j) n : ℂ) :=
      tabProd i j n (by omega)
    simp only [map_sub, hc]
    have hv : ∀ m < 33, (fun n => conv (jet 0) (jet 3) n -
          conv (jet 1) (jet 2) n) m = (fun _ => (0 : ℤ)) m :=
      of_allRange (by decide +kernel)
    have h := congrArg (Int.cast : ℤ → ℂ) (hv n hn)
    push_cast at h
    linear_combination h
  apply W2.HasValOn.eq_zero w_ne
  · val69
  · intro τ hτ
    have h := congrArg (eval4 τ) hz
    simp only [map_sub, eval4_mul, map_zero] at h
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination h

theorem rel2 : r 0 * r 5 - r 1 * r 4 = 0 := by
  have hz : (sectionMF 0).mul (sectionMF 5) - (sectionMF 1).mul (sectionMF 4) = 0 := by
    apply zero4
    intro n hn
    have hc (i j : Fin 7) :
        cf 4 n ((sectionMF i).mul (sectionMF j)) = (conv (jet i) (jet j) n : ℂ) :=
      tabProd i j n (by omega)
    simp only [map_sub, hc]
    have hv : ∀ m < 33, (fun n => conv (jet 0) (jet 5) n -
          conv (jet 1) (jet 4) n) m = (fun _ => (0 : ℤ)) m :=
      of_allRange (by decide +kernel)
    have h := congrArg (Int.cast : ℤ → ℂ) (hv n hn)
    push_cast at h
    linear_combination h
  apply W2.HasValOn.eq_zero w_ne
  · val69
  · intro τ hτ
    have h := congrArg (eval4 τ) hz
    simp only [map_sub, eval4_mul, map_zero] at h
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination h

theorem rel3 : r 4 * r 4 + 3 * r 0 * r 0 - 6 * r 0 * r 1 + 5 * r 1 * r 1 + 2 * r 1 * r 2 -
      r 2 * r 2 = 0 := by
  have hz : (sectionMF 4).mul (sectionMF 4) + (3 : ℂ) • (sectionMF 0).mul (sectionMF 0) -
        (6 : ℂ) • (sectionMF 0).mul (sectionMF 1) + (5 : ℂ) • (sectionMF 1).mul (sectionMF 1) +
        (2 : ℂ) • (sectionMF 1).mul (sectionMF 2) - (sectionMF 2).mul (sectionMF 2) = 0 := by
    apply zero4
    intro n hn
    have hc (i j : Fin 7) :
        cf 4 n ((sectionMF i).mul (sectionMF j)) = (conv (jet i) (jet j) n : ℂ) :=
      tabProd i j n (by omega)
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hc]
    have hv : ∀ m < 33, (fun n => conv (jet 4) (jet 4) n + 3 * conv (jet 0) (jet 0) n -
          6 * conv (jet 0) (jet 1) n + 5 * conv (jet 1) (jet 1) n + 2 * conv (jet 1) (jet 2) n -
          conv (jet 2) (jet 2) n) m = (fun _ => (0 : ℤ)) m :=
      of_allRange (by decide +kernel)
    have h := congrArg (Int.cast : ℤ → ℂ) (hv n hn)
    push_cast at h
    linear_combination h
  apply W2.HasValOn.eq_zero w_ne
  · val69
  · intro τ hτ
    have h := congrArg (eval4 τ) hz
    simp only [map_add, map_sub, map_smul, smul_eq_mul, eval4_mul, map_zero] at h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination h

theorem rel4 : r 6 * r 6 - 5 * r 0 * r 0 - 2 * r 0 * r 1 + 3 * r 1 * r 1 - 2 * r 1 * r 2 -
      6 * r 2 * r 2 - 4 * r 2 * r 3 - r 3 * r 3 = 0 := by
  have hz : (sectionMF 6).mul (sectionMF 6) - (5 : ℂ) • (sectionMF 0).mul (sectionMF 0) -
        (2 : ℂ) • (sectionMF 0).mul (sectionMF 1) + (3 : ℂ) • (sectionMF 1).mul (sectionMF 1) -
        (2 : ℂ) • (sectionMF 1).mul (sectionMF 2) - (6 : ℂ) • (sectionMF 2).mul (sectionMF 2) -
        (4 : ℂ) • (sectionMF 2).mul (sectionMF 3) - (sectionMF 3).mul (sectionMF 3) = 0 := by
    apply zero4
    intro n hn
    have hc (i j : Fin 7) :
        cf 4 n ((sectionMF i).mul (sectionMF j)) = (conv (jet i) (jet j) n : ℂ) :=
      tabProd i j n (by omega)
    simp only [map_add, map_sub, map_smul, smul_eq_mul, hc]
    have hv : ∀ m < 33, (fun n => conv (jet 6) (jet 6) n - 5 * conv (jet 0) (jet 0) n -
          2 * conv (jet 0) (jet 1) n + 3 * conv (jet 1) (jet 1) n - 2 * conv (jet 1) (jet 2) n -
          6 * conv (jet 2) (jet 2) n - 4 * conv (jet 2) (jet 3) n -
          conv (jet 3) (jet 3) n) m = (fun _ => (0 : ℤ)) m :=
      of_allRange (by decide +kernel)
    have h := congrArg (Int.cast : ℤ → ℂ) (hv n hn)
    push_cast at h
    linear_combination h
  apply W2.HasValOn.eq_zero w_ne
  · val69
  · intro τ hτ
    have h := congrArg (eval4 τ) hz
    simp only [map_add, map_sub, map_smul, smul_eq_mul, eval4_mul, map_zero] at h
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination h

abbrev t := r 1
abbrev v := r 4
abbrev z := r 6

theorem model :
    r 2 = t^2 ∧ r 3 = t^3 ∧ r 5 = t*v ∧
    v^2 = t^4 - 2*t^3 - 5*t^2 + 6*t - 3 ∧
    z^2 = t^6 + 4*t^5 + 6*t^4 + 2*t^3 - 3*t^2 + 2*t + 5 := by
  have h := rel0
  have k := rel1
  have m := rel2
  have f := rel3
  have g := rel4
  rw [r_zero, one_mul] at h k m
  have h2 : r 2 = t^2 := by unfold t; linear_combination h
  rw [h2] at k
  have h3 : r 3 = t^3 := by unfold t; linear_combination k
  rw [r_zero, h2] at f
  rw [r_zero, h2, h3] at g
  refine ⟨h2, h3, sub_eq_zero.mp m, ?_, ?_⟩
  · unfold t v at *
    linear_combination f
  · unfold t z at *
    linear_combination g

end
end Paper60.OpusBases.X69.Model

#print axioms Paper60.OpusBases.X69.Model.model
