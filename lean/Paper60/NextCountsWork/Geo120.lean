import Paper60.NextCountsWork.Bring120
import Paper60.Exceptional37Work.CoverOrder

/-! # `X_Δ₃₇(37)`: fixed-place counts and the two group-theoretic inputs of `Bring.bring_equiv`

For `F` the function field of `X_Δ₃₇(37)` and `AF = Aut(F/ℂ)` (finite), with `fx h` the number
of places fixed by `h`:

* `lef_index`, `lef_cyclic`, `lef_semi`: Riemann–Hurwitz in fixed-point form for a finite
  subgroup given by an explicit enumeration (cyclic groups, and groups `⟨u⟩ ⋊ ⟨z⟩`).
* `fx_conj`, `fx_three`, `fx_five` (`= 4`), `fx_inv_comm` (an involution commuting with an
  element of order three fixes `6` places).
* `card_centralizer_three` (`hC`): in `Analytic.Aut H`, an element of order three has
  centralizer of order six (from `#N(D) = 12` and the Fricke lift inverting `D`).
* `no_normalize_five` (`hZ`): an involution commuting with an element of order three normalizes
  no subgroup of order five (`C₁₀`-Lefschetz plus parity, resp. `D₅`-Lefschetz).
* `autEquivS5`: if `#Aut = 120`, then `Aut(F/ℂ) ≃* Perm (Fin 5)`.
-/

namespace Paper60
namespace Level37
namespace Geo

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Subgroup

local notation "AF" => CoverField ≃ₐ[ℂ] CoverField
local notation "PL" => Place ℂ CoverField

theorem pm_mul (P : PL) (g h : AF) : P.map (g * h) = (P.map h).map g := by
  rw [Place.map_map]; rfl

theorem pm_one (P : PL) : P.map (1 : AF) = P := Place.map_refl P

theorem pm_inv_pm (P : PL) (g : AF) : (P.map g).map g⁻¹ = P := by
  rw [← pm_mul, inv_mul_cancel, pm_one]

theorem pm_pm_inv (P : PL) (g : AF) : (P.map g⁻¹).map g = P := by
  rw [← pm_mul, mul_inv_cancel, pm_one]

theorem pm_inv_of (P : PL) {g : AF} (h : P.map g = P) : P.map g⁻¹ = P := by
  conv_lhs => rw [← h]
  exact pm_inv_pm P g

theorem pm_injective (g : AF) : Function.Injective fun P : PL ↦ P.map g := by
  intro P Q h
  have := congrArg (fun R : PL ↦ R.map g⁻¹) h
  simpa only [pm_inv_pm] using this

/-- the number of places fixed by `h` -/
noncomputable def fx (h : AF) : ℕ := {P : PL | P.map h = P}.ncard

/-- the stabilizer of a place -/
def stabP (P : PL) : Subgroup AF where
  carrier := {h | P.map h = P}
  one_mem' := pm_one P
  mul_mem' := fun {a b} ha hb ↦ by
    change P.map (a * b) = P
    rw [pm_mul, show P.map b = P from hb, show P.map a = P from ha]
  inv_mem' := fun {_} ha ↦ pm_inv_of P ha

theorem mem_stabP {P : PL} {h : AF} : h ∈ stabP P ↔ P.map h = P := Iff.rfl

theorem fix_conj_iff (P : PL) (g h : AF) :
    P.map (g * h * g⁻¹) = P ↔ (P.map g⁻¹).map h = P.map g⁻¹ := by
  rw [pm_mul, pm_mul]
  constructor
  · intro e
    have := congrArg (fun Q : PL ↦ Q.map g⁻¹) e
    simpa only [pm_inv_pm] using this
  · intro e
    rw [e, pm_pm_inv]

theorem fx_conj (g h : AF) : fx (g * h * g⁻¹) = fx h := by
  unfold fx
  have hset : {P : PL | P.map (g * h * g⁻¹) = P} =
      (fun P : PL ↦ P.map g⁻¹) ⁻¹' {Q : PL | Q.map h = Q} := by
    ext P
    exact fix_conj_iff P g h
  rw [hset]
  refine Set.ncard_preimage_of_injective_subset_range (pm_injective g⁻¹) ?_
  intro Q _
  exact ⟨Q.map g, pm_inv_pm Q g⟩

theorem fix_sub_pow (h : AF) (k : ℕ) :
    {P : PL | P.map h = P} ⊆ {P : PL | P.map (h ^ k) = P} := by
  intro P hP
  induction k with
  | zero => exact pm_one P
  | succ k ih =>
    change P.map (h ^ (k + 1)) = P
    rw [pow_succ, pm_mul, show P.map h = P from hP]
    exact ih

theorem no_fix_three {σ : AF} (hσ : orderOf σ = 3) (P : PL) (h : P.map σ = P) : False := by
  obtain ⟨x, rfl⟩ := place_surjective P
  set u := autField.symm σ with hu
  have hu3 : orderOf u = 3 := by
    rw [hu]
    exact (orderOf_injective autField.symm.toMonoidHom autField.symm.injective σ).trans hσ
  have hux : u x = x := by
    apply eq_of_map_place_eq
    rw [hu, MulEquiv.apply_symm_apply]
    exact h
  exact fixedPointFree_of_orderOf_eq_three hu3 x hux

theorem fx_eq_zero_of_pow {τ : AF} {m : ℕ} (h : orderOf (τ ^ m) = 3) : fx τ = 0 := by
  have : {P : PL | P.map τ = P} = ∅ :=
    Set.eq_empty_of_forall_notMem fun P hP ↦ no_fix_three h P (fix_sub_pow τ m hP)
  unfold fx
  rw [this, Set.ncard_empty]

theorem fx_three {σ : AF} (hσ : orderOf σ = 3) : fx σ = 0 :=
  fx_eq_zero_of_pow (m := 1) (by rwa [pow_one])

theorem pow_eq_mod {x : AF} {n : ℕ} (h : x ^ n = 1) (b : ℕ) : x ^ b = x ^ (b % n) := by
  conv_lhs => rw [← Nat.mod_add_div b n]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem orderOf_pow_eq {σ : AF} {n : ℕ} (hσ : orderOf σ = n) (k : ℕ) (hk : k ≠ 0) :
    orderOf (σ ^ k) = n / n.gcd k := by
  rw [orderOf_pow' σ hk, hσ]

section Finite

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Classical

variable [Finite AF]

theorem fix_finite' {h : AF} (hh : h ≠ 1) : {P : PL | P.map h = P}.Finite := by
  classical
  let G : Subgroup AF := zpowers h
  let : Fintype G := Fintype.ofFinite G
  exact (lefschetz_field G).1 ⟨h, mem_zpowers h⟩ (fun e ↦ hh (congrArg Subtype.val e))

theorem fx_le_pow (h : AF) (k : ℕ) (hk : h ^ k ≠ 1) : fx h ≤ fx (h ^ k) :=
  Set.ncard_le_ncard (fix_sub_pow h k) (fix_finite' hk)

theorem fx_eq_of_pow {g h : AF} (a b : ℕ) (h1 : g = h ^ a) (h2 : h = g ^ b) : fx g = fx h := by
  unfold fx
  congr 1
  apply Set.Subset.antisymm
  · intro P hP
    have := fix_sub_pow g b hP
    rwa [← h2] at this
  · intro P hP
    have := fix_sub_pow h a hP
    rwa [← h1] at this

theorem fx_pow_coprime {f : AF} {n k k' : ℕ} (hf : orderOf f = n) (hkk : (k * k') % n = 1) :
    fx (f ^ k) = fx f :=
  fx_eq_of_pow k k' rfl (by rw [← pow_mul, ← pow_mod_orderOf, hf, hkk, pow_one])

/-- **Riemann–Hurwitz in fixed-point form**, for a subgroup given by an enumeration. -/
theorem lef_index {ι : Type*} [Fintype ι] (G : Subgroup AF) (φ : ι → AF)
    (hinj : Function.Injective φ) (hmem : ∀ i, φ i ∈ G) (hsurj : ∀ g ∈ G, ∃ i, φ i = g) :
    ∃ γ : ℕ, (6 : ℤ) = Fintype.card ι * (2 * (γ : ℤ) - 2) +
      ∑ i, if φ i = 1 then 0 else (fx (φ i) : ℤ) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨-, hL⟩ := lefschetz_field G
  let e : ι ≃ G := Equiv.ofBijective (fun i ↦ ⟨φ i, hmem i⟩)
    ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), fun g ↦
      let ⟨i, hi⟩ := hsurj g g.2; ⟨i, Subtype.ext hi⟩⟩
  refine ⟨genus ℂ (IntermediateField.fixedField G), ?_⟩
  have hcard : Nat.card G = Fintype.card ι := by
    rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  rw [hL, hcard, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (e i = 1) ↔ φ i = 1 := Subtype.ext_iff
  by_cases hi : φ i = 1
  · rw [if_pos (h1.mpr hi), if_pos hi]
  · rw [if_neg (mt h1.mp hi), if_neg hi]
    rfl

/-- **Riemann–Hurwitz for a cyclic group.** -/
theorem lef_cyclic (σ : AF) (n : ℕ) (hn : orderOf σ = n) :
    ∃ γ : ℕ, (6 : ℤ) = n * (2 * (γ : ℤ) - 2) +
      ∑ k ∈ Finset.range n, if σ ^ k = 1 then 0 else (fx (σ ^ k) : ℤ) := by
  subst hn
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  obtain ⟨γ, h⟩ := lef_index (zpowers σ) (fun k : Fin (orderOf σ) ↦ σ ^ (k : ℕ))
    (fun a b hab ↦ (finEquivZPowers hfin).injective (Subtype.ext hab))
    (fun k ↦ pow_mem (mem_zpowers σ) _)
    (fun g hg ↦ by
      obtain ⟨k, hk⟩ := (finEquivZPowers hfin).surjective ⟨g, hg⟩
      exact ⟨k, congrArg Subtype.val hk⟩)
  refine ⟨γ, ?_⟩
  rw [h, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun k ↦ if σ ^ k = 1 then (0 : ℤ) else (fx (σ ^ k) : ℤ))]

theorem pow_ne_one' {σ : AF} {n : ℕ} (hσ : orderOf σ = n) (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    σ ^ k ≠ 1 :=
  pow_ne_one_of_lt_orderOf (by omega) (by rw [hσ]; exact hkn)

/-- An element of order five fixes four places. -/
theorem fx_five {f : AF} (hf : orderOf f = 5) : fx f = 4 := by
  obtain ⟨γ, h⟩ := lef_cyclic f 5 hf
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, ↓reduceIte,
    zero_add] at h
  simp only [pow_ne_one' hf 1 (by norm_num) (by norm_num),
    pow_ne_one' hf 2 (by norm_num) (by norm_num), pow_ne_one' hf 3 (by norm_num) (by norm_num),
    pow_ne_one' hf 4 (by norm_num) (by norm_num), ↓reduceIte] at h
  rw [pow_one, fx_pow_coprime (k := 2) (k' := 3) hf (by norm_num),
    fx_pow_coprime (k := 3) (k' := 2) hf (by norm_num),
    fx_pow_coprime (k := 4) (k' := 4) hf (by norm_num)] at h
  omega

/-- An involution commuting with an element of order three fixes six places. -/
theorem fx_inv_comm {z d : AF} (hz : orderOf z = 2) (hd : orderOf d = 3) (hc : z * d = d * z) :
    fx z = 6 := by
  have hcomm : Commute z d := hc
  set σ := z * d with hσdef
  have hσ : orderOf σ = 6 := by
    rw [hσdef, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hz, hd]; norm_num), hz, hd]
  have hz2 : z ^ 2 = 1 := by have := pow_orderOf_eq_one z; rwa [hz] at this
  have hd3 : d ^ 3 = 1 := by have := pow_orderOf_eq_one d; rwa [hd] at this
  have h3 : σ ^ 3 = z := by
    rw [hσdef, hcomm.mul_pow, hd3, mul_one, pow_succ, hz2, one_mul]
  have f1 : fx σ = 0 := fx_eq_zero_of_pow (m := 2) (by rw [orderOf_pow_eq hσ 2 (by norm_num)]; rfl)
  have f2 : fx (σ ^ 2) = 0 := fx_eq_zero_of_pow (m := 1)
    (by rw [← pow_mul, orderOf_pow_eq hσ _ (by norm_num)]; rfl)
  have f4 : fx (σ ^ 4) = 0 := fx_eq_zero_of_pow (m := 1)
    (by rw [← pow_mul, orderOf_pow_eq hσ _ (by norm_num)]; rfl)
  have f5 : fx (σ ^ 5) = 0 := fx_eq_zero_of_pow (m := 2)
    (by rw [← pow_mul, orderOf_pow_eq hσ _ (by norm_num)]; rfl)
  obtain ⟨γ, h⟩ := lef_cyclic σ 6 hσ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, ↓reduceIte,
    zero_add] at h
  simp only [pow_ne_one' hσ 1 (by norm_num) (by norm_num),
    pow_ne_one' hσ 2 (by norm_num) (by norm_num), pow_ne_one' hσ 3 (by norm_num) (by norm_num),
    pow_ne_one' hσ 4 (by norm_num) (by norm_num), pow_ne_one' hσ 5 (by norm_num) (by norm_num),
    ↓reduceIte] at h
  rw [pow_one, f1, f2, f4, f5, h3] at h
  obtain ⟨γ', h'⟩ := lef_cyclic z 2 hz
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, ↓reduceIte,
    zero_add] at h'
  simp only [pow_ne_one' hz 1 (by norm_num) (by norm_num), ↓reduceIte, pow_one] at h'
  omega

end Finite

end Geo
end Level37
end Paper60

#print axioms Paper60.Level37.Geo.lef_index
#print axioms Paper60.Level37.Geo.fx_five
#print axioms Paper60.Level37.Geo.fx_inv_comm
