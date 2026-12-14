import Paper60.SectionEight.Central48Hurwitz
import Mathlib.GroupTheory.NoncommCoprod

/-! # Two cyclic quartic subgroups on a genus-nine surface

Two such groups normalizing each other with distinct squares generate a
direct product. If all three involutions act freely then so does the
product of order sixteen, contradicting Riemann–Hurwitz.
-/

namespace Paper60.SectionEight.ThirtyFreePair

open Subgroup TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold ContDiff

variable {A : Type*} [Group A] [Finite A] {a b : A}

private theorem split_four (ha : orderOf a = 4) {x : A} (hx : x ∈ zpowers a) :
    x = 1 ∨ x = a ^ 2 ∨ x ^ 2 = a ^ 2 := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf, ha] at hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have h := Finset.mem_range.mp hi
  interval_cases i
  · exact .inl (pow_zero a)
  · simp
  · exact .inr (.inl rfl)
  · right; right
    rw [← pow_mul, show 3 * 2 = 4 + 2 by decide, pow_add,
      show a ^ 4 = 1 from orderOf_dvd_iff_pow_eq_one.mp ha.dvd, one_mul]

private theorem square_cases (ha : orderOf a = 4) {x : A} (hx : x ∈ zpowers a) :
    (x ^ 2 = 1 ∧ (x = 1 ∨ x = a ^ 2)) ∨ x ^ 2 = a ^ 2 := by
  rcases split_four ha hx with h | h | h
  · simp [h]
  · left
    rw [h, ← pow_mul, show 2 * 2 = 4 from rfl, orderOf_dvd_iff_pow_eq_one.mp ha.dvd]
    simp
  · exact .inr h

private theorem disjoint_four (ha : orderOf a = 4) (hb : orderOf b = 4)
    (hne : a ^ 2 ≠ b ^ 2) : Disjoint (zpowers a) (zpowers b) := by
  apply Subgroup.disjoint_def.mpr
  intro x hx hy
  by_contra hn
  rcases square_cases ha hx with ⟨e, h⟩ | e <;> rcases square_cases hb hy with ⟨d,k⟩ | d
  · exact hne ((h.resolve_left hn).symm.trans (k.resolve_left hn))
  · exact absurd (orderOf_dvd_iff_pow_eq_one.mpr (d.symm.trans e)) (by rw [hb]; decide)
  · exact absurd (orderOf_dvd_iff_pow_eq_one.mpr (e.symm.trans d)) (by rw [ha]; decide)
  · exact hne (e.symm.trans d)

omit [Finite A] in
private theorem comm_four (hd : Disjoint (zpowers a) (zpowers b))
    (ha : a ∈ normalizer (zpowers b : Set A)) (hb : b ∈ normalizer (zpowers a : Set A)) :
    ∀ x : zpowers a, ∀ y : zpowers b, Commute x.val y.val := by
  have h₁ := zpowers_le.mpr ha
  have h₂ := zpowers_le.mpr hb
  intro x y
  have hx := (mem_normalizer_iff.mp (h₁ x.property) y).mp y.property
  have hy := (mem_normalizer_iff.mp (h₂ y.property) x).mp x.property
  have he : x.val * y.val * x.val⁻¹ * y.val⁻¹ = 1 := by
    apply Subgroup.disjoint_def.mp hd
    · rw [show x.val * y.val * x.val⁻¹ * y.val⁻¹ =
          x.val * (y.val * x.val * y.val⁻¹)⁻¹ by group]
      exact mul_mem x.property (inv_mem hy)
    exact mul_mem hx (inv_mem y.property)
  exact mul_inv_eq_iff_eq_mul.mp (by simpa using mul_inv_eq_one.mp he : x.val * y.val * x.val⁻¹ = y.val)

theorem commute_of_distinct_squares (ha : orderOf a = 4) (hb : orderOf b = 4)
    (hne : a ^ 2 ≠ b ^ 2) (hn : a ∈ normalizer (zpowers b : Set A))
    (hm : b ∈ normalizer (zpowers a : Set A)) : Commute a b :=
  comm_four (disjoint_four ha hb hne) hn hm ⟨a,mem_zpowers _⟩ ⟨b,mem_zpowers _⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)

theorem no_pair [Finite B] (hg : genus ℂ (MeromorphicFunction X) = 9)
    {u v : B} (hu : orderOf u = 4) (hv : orderOf v = 4)
    (h₁ : u ∈ normalizer (zpowers v : Set B)) (h₂ : v ∈ normalizer (zpowers u : Set B))
    (fu : ∀ x, (u ^ 2) x ≠ x) (fv : ∀ x, (v ^ 2) x ≠ x)
    (fp : ∀ x, (u ^ 2 * v ^ 2) x ≠ x) : False := by
  have hne : u ^ 2 ≠ v ^ 2 := by
    intro he
    have hh : u ^ 2 * v ^ 2 = 1 := by
      rw [he, ← sq, ← pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp hv.dvd
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact fp x (by rw [hh]; rfl)
  have hd := disjoint_four hu hv hne
  have hcomm := comm_four hd h₁ h₂
  let f := MonoidHom.noncommCoprod (zpowers u).subtype (zpowers v).subtype hcomm
  have hi : Function.Injective f := by
    apply (MonoidHom.noncommCoprod_injective _ _ _).mpr
    exact ⟨Subtype.val_injective, Subtype.val_injective, by simpa using hd⟩
  have hc : Nat.card f.range = 16 := by
    rw [Nat.card_congr (MonoidHom.ofInjective hi).toEquiv.symm, Nat.card_prod,
      Nat.card_zpowers, Nat.card_zpowers, hu, hv]
  have hfix (a : B) (ha : a ∈ f.range) (x : X) (hx : a x = x) : a ∈ zpowers (u ^ 2) := by
    obtain ⟨⟨b,c⟩,rfl⟩ := ha
    change (b.val * c.val) x = x at hx
    have hs : (b.val ^ 2 * c.val ^ 2) x = x := by
      rw [← (hcomm b c).mul_pow, sq, Diffeomorph.mul_apply, hx, hx]
    change b.val * c.val ∈ _
    rcases square_cases hu b.property with ⟨hb,hb'⟩ | hb <;>
      rcases square_cases hv c.property with ⟨hv',hc''⟩ | hv' <;>
      rw [hb,hv'] at hs
    · rcases hb' with e | e <;> rcases hc'' with d | d <;> rw [e,d] at hx ⊢
      · simp
      · exact (fv x (by simpa using hx)).elim
      · exact (fu x (by simpa using hx)).elim
      · exact (fp x hx).elim
    · exact (fv x (by simpa using hs)).elim
    · exact (fu x (by simpa using hs)).elim
    · exact (fp x hs).elim
  have hm : u ^ 2 ∈ f.range :=
    ⟨(⟨_,pow_mem (mem_zpowers u) 2⟩,1), mul_one _⟩
  have hp : orderOf (u ^ 2) = 2 := by rw [orderOf_pow, hu]; decide
  obtain ⟨_,hr⟩ := Central48.hurwitz_fixed_field f.range hm (by rw [hp]; decide) hfix
  have he : {x : X | (u ^ 2) x = x} = ∅ := Set.eq_empty_of_forall_notMem fu
  rw [he, Nat.card_coe_set_eq, Set.ncard_empty, hc, hg] at hr
  omega

end Paper60.SectionEight.ThirtyFreePair
