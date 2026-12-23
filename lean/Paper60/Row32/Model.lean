import Paper60.Row32.Relations

/-! # A normal form for all 32 modular automorphisms

The first coordinate is the exponent of the rotation. The second runs
through the four automorphisms of a cyclic group of order eight.
Distinctness follows by conjugating the rotation and then cancelling.
Thus the known modular order proves that these forms exhaust the group.
-/

namespace Paper60.Row32

open NearHurwitzWork.L32
open Subgroup

noncomputable section

abbrev A := Analytic.Aut H
abbrev G := Analytic.modularAutSubgroup H
theorem card_G : Nat.card G = 32 := modular_card
theorem r_mem : r ∈ G := psi_isModular _
theorem c_mem : c ∈ G := psi_isModular _

abbrev M := Fin 8 × Fin 4

def u : Fin 4 → ℕ := ![1, 3, 7, 5]
def k : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- Multiplication of normal forms in the holomorph of the cyclic group of order eight. -/
def prod (x y : M) : M :=
  (⟨(x.1.val + u x.2 * y.1.val) % 8, Nat.mod_lt _ (by decide)⟩, k x.2 y.2)

private def s : Fin 4 → A := ![1, e, w, e * w]

private theorem s_prod (i j : Fin 4) : s i * s j = s (k i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [s, k, mul_assoc, w_two, e_two, ← e_w] <;>
    first
    | rw [← mul_assoc, e_two, one_mul]
    | rw [← mul_assoc, ← e_w, mul_assoc, w_two, mul_one]
    | rw [← mul_assoc w, ← e_w, mul_assoc, w_two, mul_one, e_two]

private theorem s_r (i : Fin 4) : s i * r = r ^ u i * s i := by
  fin_cases i
  · change 1 * r = r ^ 1 * 1
    simp
  · exact e_r
  · exact w_r
  · change e * w * r = r ^ 5 * (e * w)
    have h : e * r ^ 7 = (r ^ 3) ^ 7 * e := SemiconjBy.pow_right e_r 7
    have h' := pow_mod_orderOf r 21
    rw [order_r] at h'
    rw [mul_assoc, w_r, ← mul_assoc, h, ← pow_mul, mul_assoc]
    exact congrArg (· * (e * w)) h'.symm

def f (x : M) : A := r ^ x.1.val * s x.2

theorem f_prod (x y : M) : f (prod x y) = f x * f y := by
  have h : s x.2 * r ^ y.1.val = (r ^ u x.2) ^ y.1.val * s x.2 :=
    SemiconjBy.pow_right (s_r x.2) _
  have h' := pow_mod_orderOf r (x.1.val + u x.2 * y.1.val)
  rw [order_r] at h'
  simp only [f, prod]
  rw [h', pow_add, pow_mul, ← s_prod, mul_assoc (r ^ x.1.val) (s x.2), ← mul_assoc (s x.2),
    h, mul_assoc, mul_assoc]

theorem f_inj : Function.Injective f := by
  rintro ⟨i, j⟩ ⟨l, m⟩ he
  have hz (x : M) : f x * r = r ^ u x.2 * f x := by
    rw [f, mul_assoc, s_r, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm]
  have hu : r ^ u j = r ^ u m := by
    apply mul_right_cancel (b := f (l, m))
    exact ((congrArg (fun a => r ^ u j * a) he.symm).trans
      ((hz (i, j)).symm.trans (congrArg (· * r) he))).trans (hz (l, m))
  have hb (j : Fin 4) : u j ∈ Set.Iio (orderOf r) := by
    rw [Set.mem_Iio, order_r]
    revert j
    decide
  have hju := pow_injOn_Iio_orderOf (hb j) (hb m) hu
  have hinj : ∀ a b, u a = u b → a = b := by decide
  obtain rfl := hinj j m hju
  change r ^ i.val * s j = r ^ l.val * s j at he
  have hb' (i : Fin 8) : i.val ∈ Set.Iio (orderOf r) := by
    rw [Set.mem_Iio, order_r]
    exact i.isLt
  have := pow_injOn_Iio_orderOf (hb' i) (hb' l) (mul_right_cancel he)
  rw [Fin.ext this]

/-- Every modular automorphism has one of the 32 checked normal forms. -/
theorem exhaustive {a : A} (ha : a ∈ G) : ∃ x, f x = a := by
  classical
  have hs : ∀ i, s i ∈ G := by
    intro i
    fin_cases i
    · exact G.one_mem
    · exact psi_isModular eN
    · exact psi_isModular wN
    · exact G.mul_mem (psi_isModular eN) (psi_isModular wN)
  let F : M → G := fun x => ⟨f x, G.mul_mem (G.pow_mem r_mem _) (hs x.2)⟩
  have hi : Function.Injective F := fun _ _ he => f_inj (congrArg Subtype.val he)
  have he : Nonempty (M ≃ G) := Finite.card_eq.mp (by rw [card_G, Nat.card_prod]; simp)
  obtain ⟨x, hx⟩ := hi.surjective_of_finite he.some ⟨a, ha⟩
  exact ⟨x, congrArg Subtype.val hx⟩

abbrev c₀ : M := (7, 1)
abbrev z₀ : M := (4, 0)
abbrev q₀ : M := (2, 0)
abbrev id₀ : M := (0, 0)

def z := r ^ 4
def q := r ^ 2

theorem f_id : f id₀ = 1 := by
  change r ^ 0 * 1 = 1
  simp
theorem f_z : f z₀ = z := mul_one _
theorem f_q : f q₀ = q := mul_one _
theorem f_c : f c₀ = c := by
  change r ^ 7 * psi (rN * cN) = c
  rw [map_mul]
  change r ^ 7 * (r * c) = c
  rw [← mul_assoc, ← pow_succ, show 7 + 1 = orderOf r from order_r.symm,
    pow_orderOf_eq_one, one_mul]

theorem z_order : orderOf z = 2 := by
  rw [z, orderOf_pow_of_dvd (by decide : 4 ≠ 0) (by rw [order_r]; decide), order_r]
theorem c_sq : c ^ 2 = z := by
  rw [sq, ← f_c, ← f_prod]
  exact f_z
theorem c_order : orderOf c = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · change c ^ 2 ≠ 1
    rw [c_sq]
    exact (orderOf_eq_prime_iff.mp z_order).2
  · change c ^ (2 * 2) = 1
    rw [pow_mul, c_sq, ← z_order, pow_orderOf_eq_one]

theorem z_comm {a : A} (ha : a ∈ G) : Commute a z := by
  obtain ⟨x, rfl⟩ := exhaustive ha
  have test : ∀ y, prod y z₀ = prod z₀ y := by decide +kernel
  rw [Commute, SemiconjBy, ← f_z, ← f_prod, ← f_prod, test]

/-- Multiplication by the central involution preserves every other involution class. -/
theorem conj_partner {a : A} (ha : a ∈ G) (ha' : orderOf a = 2) (hne : a ≠ z) :
    ∃ b : A, b * a * b⁻¹ = z * a := by
  obtain ⟨x, rfl⟩ := exhaustive ha
  have test : ∀ y, prod y y = id₀ → y ≠ id₀ → y ≠ z₀ →
      ∃ b, prod b y = prod (prod z₀ y) b := by decide +kernel
  obtain ⟨h, h'⟩ := orderOf_eq_prime_iff.mp ha'
  obtain ⟨b, hb⟩ := test x (f_inj (by rw [f_prod, ← sq, h, f_id]))
    (fun hx => h' (hx ▸ f_id)) (fun hx => hne (hx ▸ f_z))
  refine ⟨f b, ?_⟩
  rw [mul_inv_eq_iff_eq_mul, ← f_z, ← f_prod, ← f_prod, ← f_prod, hb]

theorem centralizer_exponent {a : A} (ha : a ∈ G) (hc : Commute a c) :
    a ^ 4 = 1 := by
  obtain ⟨x, rfl⟩ := exhaustive ha
  have test : ∀ y, prod y c₀ = prod c₀ y →
      prod (prod y y) (prod y y) = id₀ := by decide +kernel
  rw [Commute, SemiconjBy, ← f_c, ← f_prod, ← f_prod] at hc
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq, sq, ← f_prod, ← f_prod,
    test _ (f_inj hc), f_id]

theorem sq_of_eight {a : A} (ha : a ∈ G) (ho : orderOf a = 8) :
    a ^ 2 = q ∨ a ^ 2 = q⁻¹ := by
  obtain ⟨x, rfl⟩ := exhaustive ha
  have test : ∀ y, prod (prod y y) (prod y y) ≠ id₀ →
      prod y y = q₀ ∨ prod (prod y y) q₀ = id₀ := by decide +kernel
  have h : f x ^ 4 ≠ 1 := by rw [Ne, ← orderOf_dvd_iff_pow_eq_one, ho]; decide
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq, sq, ← f_prod, ← f_prod] at h
  rcases test x (fun he => h (he ▸ f_id)) with h' | h'
  · left
    rw [sq, ← f_prod, h', f_q]
  · right
    rw [eq_inv_iff_mul_eq_one, sq, ← f_q, ← f_prod, ← f_prod, h', f_id]

theorem q_conj : q * c * q⁻¹ = c⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← f_c, ← f_q, ← f_prod, ← f_prod]
  rfl

theorem q_not_comm : ¬ Commute q c := by
  rw [Commute, SemiconjBy, ← f_c, ← f_q, ← f_prod, ← f_prod]
  exact fun h => absurd (f_inj h) (by decide)

/-- The first four powers of the rotation give distinct cosets of the centralizer. -/
theorem index_c : 4 ≤ (centralizer ({c} : Set A)).index := by
  let C := centralizer ({c} : Set A)
  let t (i : Fin 4) : M := (⟨i.val, by omega⟩, 0)
  have test : ∀ i j, prod (t i) (prod c₀ (t j)) = prod (t j) (prod c₀ (t i)) → i = j := by
    unfold t
    decide +kernel
  rw [index_eq_card, ← Nat.card_fin 4]
  refine Nat.card_le_card_of_injective (fun i : Fin 4 =>
    (QuotientGroup.mk (f (t i)) : A ⧸ C)) ?_
  intro i j h
  have he := (mem_centralizer_singleton_iff.mp (QuotientGroup.eq.mp h)).eq
  change (f (t i))⁻¹ * f (t j) * c = c * ((f (t i))⁻¹ * f (t j)) at he
  have hcomm : f (t i) * f (t j) = f (t j) * f (t i) := by
    rw [← f_prod, ← f_prod]
    have hp : ∀ i j, prod (t i) (t j) = prod (t j) (t i) := by unfold t; decide +kernel
    exact congrArg f (hp i j)
  apply test i j
  apply f_inj
  simp only [f_prod, f_c]
  have h' : (f (t i))⁻¹ * f (t j) * f (t i) = f (t j) := by
    rw [mul_assoc, ← hcomm, inv_mul_cancel_left]
  calc
    _ = f (t i) * (c * ((f (t i))⁻¹ * f (t j))) * f (t i) := by rw [mul_assoc, mul_assoc, h']
    _ = _ := by rw [← he]; group

end
end Paper60.Row32
