import Paper60.X0Aut.Signature96

/-! # A restriction on the core involution for X₀(96) -/
namespace Paper60.X0Aut.L96

/-- An automorphism of order divisible by three cannot commute with
the half translation, even after an arbitrary change of coordinates. -/
theorem no_conjugate_half {v w : Analytic.Aut H} (hw : 3 ∣ orderOf w)
    (hc : Commute v w) (g : Analytic.Aut H) : MulAut.conj g v ≠ a := by
  intro he
  have h := hc.map (MulAut.conj g)
  rw [he] at h
  have hm := centralizer_half (Subgroup.mem_centralizer_singleton_iff.mpr h.symm)
  have hd := M.orderOf_dvd_natCard hm
  rw [MulEquiv.orderOf_eq, show Nat.card M = 64 from modular_card] at hd
  exact absurd (hw.trans hd) (by decide)

/-- If the modular subgroup is proper, its normal core contains a
noncuspidal stabilizer involution outside the full conjugacy class of
the half translation. The same point is fixed by a commuting element
of order three. -/
theorem core_involution_of_overgroup (h : Nat.card (Analytic.Aut H) ≠ 64) :
    ∃ (v w : Analytic.Aut H) (x : X), v ∈ M.normalCore ∧ orderOf v = 2 ∧
      orderOf w = 3 ∧ Commute v w ∧ x ∉ cusps ∧ v x = x ∧ w x = x ∧
      ∀ g : Analytic.Aut H, MulAut.conj g v ≠ a := by
  obtain ⟨u, x, hu, hx, hn, hm⟩ := six_fixed (final_pair.resolve_left h)
  have h2 : orderOf (u ^ 3) = 2 := by rw [orderOf_pow' u (n := 3) (by decide), hu]; decide
  have h3 : orderOf (u ^ 2) = 3 := by rw [orderOf_pow' u (n := 2) (by decide), hu]; decide
  have hc : Commute (u ^ 3) (u ^ 2) := ((Commute.refl u).pow_left 3).pow_right 2
  refine ⟨u ^ 3, u ^ 2, x, hm, h2, h3, hc, hn, ?_, ?_, no_conjugate_half h3.symm.dvd hc⟩
  · change u (u (u x)) = x
    simp only [hx]
  · change u (u x) = x
    simp only [hx]

open OpusBases.X96T (tAut tAut_isModular)

/-- In the order-192 case the stabilizer of the core conjugacy class of
the half translation is precisely the modular subgroup. Thus a nonmodular
element moves the entire class, even allowing a change of representative. -/
theorem modular_iff_core_conjugate_half (h : Nat.card (Analytic.Aut H) ≠ 64)
    (g : Analytic.Aut H) :
    Analytic.IsModular g ↔ ∃ u ∈ M.normalCore, g * a * g⁻¹ = u * a * u⁻¹ := by
  change g ∈ M ↔ _
  constructor
  · intro hg
    by_cases hc : g ∈ M.normalCore
    · exact ⟨g, hc, rfl⟩
    have hu : g * tAut ∈ M.normalCore :=
      (Subgroup.mul_mem_iff_of_index_two (core_index h) (a := ⟨g, hg⟩)
        (b := ⟨tAut, tAut_isModular⟩)).mpr (iff_of_false hc (translation_not_in_core h))
    refine ⟨g * tAut, hu, ?_⟩
    rw [a_eq]
    group
  · rintro ⟨u, hu, he⟩
    have hc : Commute (u⁻¹ * g) a := by
      change u⁻¹ * g * a = a * (u⁻¹ * g)
      calc
        _ = u⁻¹ * (g * a * g⁻¹) * g := by group
        _ = _ := by rw [he]; group
    exact (M.mul_mem_cancel_left (M.inv_mem (M.normalCore_le hu))).mp
      (centralizer_half (Subgroup.mem_centralizer_singleton_iff.mpr hc))

/-- An order-three automorphism cycles three distinct core conjugacy
classes of involutions, starting with the half translation. -/
theorem half_class_period_three (h : Nat.card (Analytic.Aut H) ≠ 64)
    {g : Analytic.Aut H} (hg : orderOf g = 3) (i j : ℕ) :
    (∃ u ∈ M.normalCore, MulAut.conj (g ^ i) a =
      MulAut.conj u (MulAut.conj (g ^ j) a)) ↔ i ≡ j [MOD 3] := by
  have hp : g ^ i = g ^ j ↔ i ≡ j [MOD 3] := by rw [pow_eq_pow_iff_modEq, hg]
  constructor
  · rintro ⟨u, hu, he⟩
    let z := (g ^ j)⁻¹ * g ^ i
    have hz : z ∈ M := by
      apply (modular_iff_core_conjugate_half h z).mpr
      refine ⟨_, Subgroup.Normal.conj_mem _ hu (g ^ j)⁻¹, ?_⟩
      change g ^ i * a * (g ^ i)⁻¹ = u * (g ^ j * a * (g ^ j)⁻¹) * u⁻¹ at he
      dsimp [z]
      calc
        _ = (g ^ j)⁻¹ * (g ^ i * a * (g ^ i)⁻¹) * g ^ j := by group
        _ = _ := by rw [he]; group
    have h3 (n : ℕ) : (g ^ n) ^ 3 = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← hg, pow_orderOf_eq_one, one_pow]
    have hz3 : z ^ 3 = 1 := by
      have hc : Commute (g ^ j)⁻¹ (g ^ i) := ((Commute.refl g).pow_left j).inv_left.pow_right i
      unfold z
      rw [hc.mul_pow, inv_pow, h3, h3, inv_one, one_mul]
    have hd := M.orderOf_dvd_natCard hz
    rw [show Nat.card M = 64 from modular_card] at hd
    have hone : orderOf z ∣ 1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz3) hd
    exact hp.mp (inv_mul_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hone))).symm
  · intro hij
    exact ⟨1, M.normalCore.one_mem, by rw [hp.mpr hij]; simp⟩

local instance : Finite (Analytic.Aut H) := OpusBases.X96T.finiteAut

/-- Each of the three classes contains a translated copy of the distinct
pair of half translations at infinity and zero. The involution in the
order-six stabilizer supplies a seventh element outside all three. -/
theorem seven_core_involutions (h : Nat.card (Analytic.Aut H) ≠ 64) :
    7 ≤ Nat.card {z : Analytic.Aut H // z ∈ M.normalCore ∧ orderOf z = 2} := by
  obtain ⟨v, g, _, hv, hv2, hg, _, _, _, _, hsep⟩ := core_involution_of_overgroup h
  obtain ⟨u, hu, he⟩ := conjugate_in_core h
  have ha : orderOf a = 2 := by
    rw [a_eq, orderOf_pow' tAut (n := 2) (by decide), OpusBases.X96T.orderOf_tAut]
    decide
  let d : Bool → Analytic.Aut H := fun c => if c then b else a
  have hd : Function.Injective d := by
    intro c e
    cases c <;> cases e <;> intro heq
    · rfl
    · exact (b_ne_a heq.symm).elim
    · exact (b_ne_a heq).elim
    · rfl
  have rep (c : Bool) : ∃ k ∈ M.normalCore, d c = MulAut.conj k a := by
    cases c
    · exact ⟨1, M.normalCore.one_mem, by simp [d]⟩
    · exact ⟨u, hu, he.symm⟩
  let f (i : Fin 3) (c : Bool) := MulAut.conj (g ^ i.val) (d c)
  have pair (i : Fin 3) (c : Bool) :
      ∃ k ∈ M.normalCore, f i c = MulAut.conj k (MulAut.conj (g ^ i.val) a) := by
    obtain ⟨k, hk, ek⟩ := rep c
    refine ⟨_, Subgroup.Normal.conj_mem _ hk (g ^ i.val), ?_⟩
    simp only [f, ek, MulAut.conj_apply]
    group
  have fi (i j : Fin 3) (c e : Bool) (eq : f i c = f j e) : i = j := by
    obtain ⟨p, hp, ep⟩ := pair i c
    obtain ⟨q, hq, eq'⟩ := pair j e
    have hm : i.val ≡ j.val [MOD 3] := by
      apply (half_class_period_three h hg _ _).mp
      refine ⟨p⁻¹ * q, M.normalCore.mul_mem (M.normalCore.inv_mem hp) hq, ?_⟩
      rw [map_mul, map_inv, MulAut.mul_apply, ← eq', ← eq, ep]
      exact ((MulAut.conj p).symm_apply_apply _).symm
    change i.val % 3 = j.val % 3 at hm
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hm
    exact Fin.ext hm
  have outside (i : Fin 3) (c : Bool) : v ≠ f i c := by
    obtain ⟨k, _, ek⟩ := rep c
    intro eq
    apply hsep (g ^ i.val * k)⁻¹
    rw [eq, map_inv, map_mul]
    unfold f
    rw [ek]
    exact (MulAut.conj (g ^ i.val) * MulAut.conj k).symm_apply_apply a
  let F : Option (Fin 3 × Bool) → {z : Analytic.Aut H // z ∈ M.normalCore ∧ orderOf z = 2}
    | none => ⟨v, hv, hv2⟩
    | some (i, c) => ⟨f i c, by
        obtain ⟨k, hk, ek⟩ := rep c
        unfold f
        rw [ek, MulEquiv.orderOf_eq, MulEquiv.orderOf_eq]
        exact ⟨Subgroup.Normal.conj_mem _ (Subgroup.Normal.conj_mem _ (a_core h) k) _, ha⟩⟩
  have inj : Function.Injective F := by
    rintro (_ | ⟨i,c⟩) (_ | ⟨j,e⟩) eq
    · rfl
    · exact (outside j e (congrArg Subtype.val eq)).elim
    · exact (outside i c (congrArg Subtype.val eq.symm)).elim
    · have ef : f i c = f j e := congrArg Subtype.val eq
      obtain rfl := fi i j c e ef
      obtain rfl := hd ((MulAut.conj (g ^ i.val)).injective ef)
      rfl
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective F inj

end Paper60.X0Aut.L96
