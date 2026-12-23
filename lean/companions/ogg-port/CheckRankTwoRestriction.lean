import Paper60.Twists
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units

/-! A rank-two restriction criterion for the non-CM part of Proposition 3.2. -/

set_option autoImplicit false

namespace Paper60

open Representation

noncomputable section

variable {k G V : Type*} [Field k] [CharZero k] [Group G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

omit [CharZero k] [FiniteDimensional k V] in
private theorem commonEigenvector_translate (ρ : Representation k G V)
    (H : Subgroup G) [H.Normal] (x : V)
    (hx : ∀ h : H, ∃ a : k, ρ h x = a • x) (g : G) (h : H) :
    ∃ a : k, ρ h (ρ g x) = a • ρ g x := by
  let h' : H := ⟨g⁻¹ * (h : G) * g, by simpa only [inv_inv] using Subgroup.Normal.conj_mem (H := H) h h.property g⁻¹⟩
  have he : (h : G) * g = g * (h' : G) := by
    change (h : G) * g = g * (g⁻¹ * (h : G) * g)
    group
  obtain ⟨a, ha⟩ := hx h'
  refine ⟨a, ?_⟩
  rw [← mul_apply_eq_comp, ← map_mul, he, map_mul, mul_apply_eq_comp, ha, map_smul]

omit [CharZero k] [FiniteDimensional k V] in
private theorem apply_eq_smul_on_eigenbasis (b : Module.Basis (Fin 2) k V)
    (F : Module.End k V) (a : Fin 2 → k) (hb : ∀ i, F (b i) = a i • b i)
    (ha : a 0 ≠ a 1) (D : Module.End k V) (hDF : Commute D F) :
    ∀ i, D (b i) = b.coord i (D (b i)) • b i := by
  have hcoord (i : Fin 2) (v : V) :
      b.coord i (F v) = a i * b.coord i v := by
    suffices h : (b.coord i).comp F = a i • b.coord i from LinearMap.congr_fun h v
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp [Ne.symm hij]
  have hainj : Function.Injective a := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ha h) |
      exact False.elim (ha h.symm)
  intro i
  have h := LinearMap.congr_fun hDF.eq (b i)
  change D (F (b i)) = F (D (b i)) at h
  rw [hb, map_smul] at h
  apply b.repr.injective
  ext j
  change b.coord j (D (b i)) = b.coord j (b.coord i (D (b i)) • b i)
  rcases eq_or_ne j i with rfl | hji
  · simp
  · have hc := hcoord j (D (b i))
    rw [← h, map_smul, smul_eq_mul] at hc
    have hz : b.coord j (D (b i)) = 0 := by
      by_contra hn
      exact hji (hainj (mul_right_cancel₀ hn hc.symm))
    simp [hz, hji]

omit [CharZero k] [FiniteDimensional k V] in
private theorem trace_of_diagonal_basis (b : Module.Basis (Fin 2) k V)
    (F : Module.End k V) (a : Fin 2 → k) (hb : ∀ i, F (b i) = a i • b i) :
    LinearMap.trace k V F = a 0 + a 1 := by
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, Fin.sum_univ_two]
  simp [LinearMap.toMatrix_apply, hb]

/-- If an irreducible rank-two representation becomes reducible on a normal
subgroup containing a nonscalar element, it has a nontrivial quadratic
self-twist killing that subgroup. -/
theorem exists_quadraticSelfTwist_of_reducible_restriction
    (ρ : Representation k G V) [ρ.IsIrreducible] (hdim : Module.finrank k V = 2)
    (H : Subgroup G) [H.Normal] (hred : ¬ Representation.IsIrreducible (ρ.comp H.subtype))
    (hns : ∃ h : H, ∀ c : k, ρ h ≠ c • (1 : Module.End k V)) :
    ∃ χ : G →* kˣ, χ ≠ 1 ∧ (∀ g, χ g ^ 2 = 1) ∧ H ≤ χ.ker ∧
      Nonempty (ρ.Equiv (scalarTwist ρ χ)) := by
  classical
  have hV : 0 < Module.finrank k V := by rw [hdim]; decide
  let : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  let : Nontrivial (Subrepresentation (ρ.comp H.subtype)) :=
    nontrivial_of_ne ⊥ ⊤ (fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h))
  obtain ⟨A, hA₀, hA₁⟩ : ∃ A : Subrepresentation (ρ.comp H.subtype), A ≠ ⊥ ∧ A ≠ ⊤ := by
    by_contra! h
    exact hred ⟨fun A => or_iff_not_imp_left.mpr (h A)⟩
  have hE₀ : A.toSubmodule ≠ ⊥ := fun h => hA₀ (Subrepresentation.toSubmodule_injective h)
  have hE₁ : A.toSubmodule ≠ ⊤ := fun h => hA₁ (Subrepresentation.toSubmodule_injective h)
  obtain ⟨t, x, hx, htx⟩ : ∃ t : G, ∃ x ∈ A.toSubmodule, ρ t x ∉ A.toSubmodule := by
    by_contra! h
    let B : Subrepresentation ρ := ⟨A.toSubmodule, h⟩
    exact (eq_bot_or_eq_top B).elim (fun h => hE₀ (congrArg Subrepresentation.toSubmodule h))
      (fun h => hE₁ (congrArg Subrepresentation.toSubmodule h))
  let y := ρ t x
  have hx0 : x ≠ 0 := fun h => htx (h ▸ by rw [map_zero]; exact A.toSubmodule.zero_mem)
  have hy0 : y ≠ 0 := by
    simpa only [y, map_zero] using (ρ.apply_bijective t).injective.ne hx0
  let : Nontrivial A.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hE₀
  have hEpos : 0 < Module.finrank k A.toSubmodule := Module.finrank_pos
  have hElt : Module.finrank k A.toSubmodule < Module.finrank k V :=
    Submodule.finrank_lt hE₁
  have hE : Module.finrank k A.toSubmodule = 1 := by omega
  have hEx : Submodule.span k {x} = A.toSubmodule := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    rw [finrank_span_singleton hx0, hE]
  have hxe (h : H) : ∃ a : k, ρ h x = a • x := by
    have hx' : ρ h x ∈ A.toSubmodule := A.apply_mem_toSubmodule h hx
    rw [← hEx, Submodule.mem_span_singleton] at hx'
    obtain ⟨a, ha⟩ := hx'
    exact ⟨a, ha.symm⟩
  have hye (h : H) : ∃ a : k, ρ h y = a • y := commonEigenvector_translate ρ H x hxe t h
  let v : Fin 2 → V := ![x, y]
  have hli : LinearIndependent k v := by
    rw [linearIndependent_fin2]
    refine ⟨hy0, fun a ha => htx ?_⟩
    change a • y = x at ha
    have ha0 : a ≠ 0 := fun h => hx0 (by simpa only [h, zero_smul] using ha.symm)
    have h := A.toSubmodule.smul_mem a⁻¹ hx
    rw [← show a • y = x from ha, smul_smul, inv_mul_cancel₀ ha0, one_smul] at h
    exact h
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb (i : Fin 2) : b i = v i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) i
  have hb0 : b 0 = x := hb 0
  have hb1 : b 1 = y := hb 1
  obtain ⟨h, hn⟩ := hns
  obtain ⟨a₀, ha₀⟩ := hxe h
  obtain ⟨a₁, ha₁⟩ := hye h
  let a : Fin 2 → k := ![a₀, a₁]
  have hdiag (i : Fin 2) : ρ h (b i) = a i • b i := by
    rw [hb]
    fin_cases i
    · exact ha₀
    · exact ha₁
  have hdiff : a 0 ≠ a 1 := by
    intro he
    apply hn (a 0)
    apply b.ext
    intro i
    rw [hdiag, LinearMap.smul_apply, one_apply_eq_self]
    fin_cases i
    · rfl
    · change a 1 • b 1 = a 0 • b 1
      rw [he]
  let B : Module.End k V := b.constr k ![x, -y]
  have hBx : B x = x := by
    conv_lhs => rw [← hb0]
    exact b.constr_basis k _ 0
  have hBy : B y = -y := by
    conv_lhs => rw [← hb1]
    exact b.constr_basis k _ 1
  have hB (i : Fin 2) : B (b i) = (![1, -1] : Fin 2 → k) i • b i := by
    fin_cases i
    · change B (b 0) = (1 : k) • b 0
      rw [hb0, one_smul, hBx]
    · change B (b 1) = (-1 : k) • b 1
      rw [hb1, neg_one_smul, hBy]
  have hBsq : B * B = 1 := by
    apply b.ext
    intro i
    rw [mul_apply_eq_comp, hB, map_smul, hB, smul_smul, one_apply_eq_self]
    fin_cases i <;> simp
  have hBtr : LinearMap.trace k V B = 0 := by
    rw [trace_of_diagonal_basis b B _ hB]
    simp
  have hcomm (h : H) : Commute B (ρ h) := by
    apply b.ext
    intro i
    fin_cases i
    · change B (ρ h (b 0)) = ρ h (B (b 0))
      rw [hb0]
      obtain ⟨c, hc⟩ := hxe h
      rw [hBx, hc, map_smul, hBx]
    · change B (ρ h (b 1)) = ρ h (B (b 1))
      rw [hb1]
      obtain ⟨c, hc⟩ := hye h
      rw [hBy, hc, map_smul, hBy, map_neg, hc, smul_neg]
  let C (g : G) : Module.End k V := ρ g * B * ρ g⁻¹
  have hCcomm (g : G) : Commute (C g) (ρ h) := by
    let h' : H := ⟨g⁻¹ * (h : G) * g, by simpa only [inv_inv] using Subgroup.Normal.conj_mem (H := H) h h.property g⁻¹⟩
    have hleft : g⁻¹ * (h : G) = (h' : G) * g⁻¹ := by simp [h', mul_assoc]
    have hright : g * (h' : G) = (h : G) * g := by simp [h', ← mul_assoc]
    change ρ g * B * ρ g⁻¹ * ρ h = ρ h * (ρ g * B * ρ g⁻¹)
    rw [mul_assoc (ρ g * B), ← map_mul, hleft, map_mul, ← mul_assoc, mul_assoc (ρ g),
      (hcomm h').eq, ← mul_assoc (ρ g), ← map_mul, hright, map_mul]
    simp only [mul_assoc]
  have hCdiag (g : G) (i : Fin 2) : C g (b i) = b.coord i (C g (b i)) • b i :=
    apply_eq_smul_on_eigenbasis b (ρ h) a hdiag hdiff (C g) (hCcomm g) i
  let c (g : G) : k := b.coord 0 (C g (b 0))
  have hCtr (g : G) : LinearMap.trace k V (C g) = 0 := by
    have ht := LinearMap.trace_conj k B (ρ.toHomUnits g)
    change LinearMap.trace k V (C g) = LinearMap.trace k V B at ht
    exact ht.trans hBtr
  have hCy (g : G) : b.coord 1 (C g (b 1)) = -c g := by
    have hh := hCtr g
    rw [trace_of_diagonal_basis b (C g) _ (hCdiag g)] at hh
    exact eq_neg_of_add_eq_zero_right hh
  have hC (g : G) : C g = c g • B := by
    apply b.ext
    intro i
    fin_cases i
    · change C g (b 0) = (c g • B) (b 0)
      rw [hCdiag, LinearMap.smul_apply]
      change c g • b 0 = c g • B (b 0)
      rw [hb0, hBx]
    · change C g (b 1) = (c g • B) (b 1)
      rw [hCdiag, hCy, LinearMap.smul_apply, hb1, hBy, smul_neg, neg_smul]
  have hB0 : B ≠ 0 := fun h => hx0 (hBx.symm.trans (by simp [h]))
  have hcsq (g : G) : c g ^ 2 = 1 := by
    have hgg : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hgg' : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h : C g * C g = 1 := by
      change (ρ g * B * ρ g⁻¹) * (ρ g * B * ρ g⁻¹) = 1
      calc
        _ = ρ g * (B * (ρ g⁻¹ * ρ g) * B) * ρ g⁻¹ := by simp only [mul_assoc]
        _ = 1 := by rw [hgg', mul_one, hBsq, mul_one, hgg]
    rw [hC, smul_mul_smul_comm, hBsq, ← pow_two] at h
    exact smul_left_injective k (one_ne_zero : (1 : Module.End k V) ≠ 0) (h.trans (one_smul _ _).symm)
  have hc0 (g : G) : c g ≠ 0 := by
    intro h
    simpa [h] using hcsq g
  let χ : G →* kˣ :=
    { toFun := fun g => Units.mk0 (c g) (hc0 g)
      map_one' := Units.ext (by
        change c 1 = 1
        apply smul_left_injective k hB0
        change c 1 • B = (1 : k) • B
        rw [← hC, one_smul]
        simp [C])
      map_mul' := fun g j => Units.ext (by
        change c (g * j) = c g * c j
        apply smul_left_injective k hB0
        change c (g * j) • B = (c g * c j) • B
        rw [← hC, mul_comm (c g), mul_smul, ← hC]
        change ρ (g * j) * B * ρ (g * j)⁻¹ = c j • (ρ g * B * ρ g⁻¹)
        have hCJ : ρ j * B * ρ j⁻¹ = c j • B := hC j
        rw [mul_inv_rev, map_mul, map_mul, ← smul_mul_assoc, ← mul_smul_comm, ← hCJ]
        simp only [mul_assoc]) }
  have hquad (g : G) : χ g ^ 2 = 1 := Units.ext (by exact hcsq g)
  have hker : H ≤ χ.ker := by
    intro h hh
    apply Units.ext
    change c h = 1
    apply smul_left_injective k hB0
    change c h • B = (1 : k) • B
    rw [← hC, one_smul]
    change ρ h * B * ρ h⁻¹ = B
    rw [← (hcomm ⟨h, hh⟩).eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have htχ : χ t ≠ 1 := by
    intro h
    have ht' : c t = 1 := congrArg (fun u : kˣ => (u : k)) h
    have hh := LinearMap.congr_fun (hC t) y
    change ρ t (B (ρ t⁻¹ y)) = (c t) • B y at hh
    rw [ht', one_smul, hBy, show ρ t⁻¹ y = x by exact ρ.inv_self_apply t x, hBx] at hh
    change y = -y at hh
    have h2 : (2 : k) • y = 0 := by
      rw [two_smul]
      exact (congrArg (fun v => v + y) hh).trans (neg_add_cancel y)
    exact hy0 ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  let e : V ≃ₗ[k] V := LinearEquiv.ofBijective B ⟨by
    intro u v huv
    exact show u = v from by
      have hh := congrArg B huv
      simpa only [← mul_apply_eq_comp, hBsq, one_apply_eq_self] using hh,
    fun u => ⟨B u, LinearMap.congr_fun hBsq u⟩⟩
  refine ⟨χ, fun h => htχ (DFunLike.congr_fun h t), hquad, hker, ⟨Representation.Equiv.mk e ?_⟩⟩
  intro g
  have hg := congrArg (fun F : Module.End k V => F * ρ g) (hC g)
  change (ρ g * B * ρ g⁻¹) * ρ g = (c g • B) * ρ g at hg
  rw [mul_assoc (ρ g * B), ← map_mul, inv_mul_cancel, map_one, mul_one, smul_mul_assoc] at hg
  change B * ρ g = (c g • ρ g) * B
  rw [smul_mul_assoc, hg, smul_smul, ← pow_two, hcsq, one_smul]

/-- On a normal subgroup containing a nonscalar element, absence of
a quadratic self-twist implies irreducibility of the restriction. -/
theorem irreducible_restriction_of_no_quadraticSelfTwist
    (ρ : Representation k G V) [ρ.IsIrreducible] (hdim : Module.finrank k V = 2)
    (H : Subgroup G) [H.Normal]
    (hns : ∃ h : H, ∀ c : k, ρ h ≠ c • (1 : Module.End k V))
    (hno : ∀ χ : G →* kˣ, χ ≠ 1 → (∀ g, χ g ^ 2 = 1) → H ≤ χ.ker →
      IsEmpty (ρ.Equiv (scalarTwist ρ χ))) :
    Representation.IsIrreducible (ρ.comp H.subtype) := by
  by_contra h
  obtain ⟨χ, hχ, hquad, hker, ⟨e⟩⟩ :=
    exists_quadraticSelfTwist_of_reducible_restriction ρ hdim H h hns
  exact (hno χ hχ hquad hker).false e

omit [CharZero k] [FiniteDimensional k V] in
/-- A scalar twist between continuous rank-two representations is continuous.
The character is read off from the first diagonal entry of a conjugated
action composed with the inverse of the untwisted action. -/
theorem continuous_scalarTwist_character_of_equiv
    {W : Type*} [AddCommGroup W] [Module k W]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace k] [IsTopologicalRing k]
    (ρ : Representation k G V) (σ : Representation k G W) (χ : G →* kˣ)
    (e : ρ.Equiv (scalarTwist σ χ))
    (b : Module.Basis (Fin 2) k V) (d : Module.Basis (Fin 2) k W)
    (hρ : Continuous fun g => LinearMap.toMatrix b b (ρ g))
    (hσ : Continuous fun g => LinearMap.toMatrix d d (σ g)) : Continuous χ := by
  let P := LinearMap.toMatrix b d e.toLinearMap
  let Q := LinearMap.toMatrix d b e.toLinearEquiv.symm.toLinearMap
  let R (g : G) := LinearMap.toMatrix b b (ρ g)
  let S (g : G) := LinearMap.toMatrix d d (σ g)
  have hPQ : P * Q = 1 := by
    change LinearMap.toMatrix b d e.toLinearMap *
      LinearMap.toMatrix d b e.toLinearEquiv.symm.toLinearMap = 1
    rw [← LinearMap.toMatrix_comp]
    have h : e.toLinearMap.comp e.toLinearEquiv.symm.toLinearMap = 1 :=
      LinearMap.ext e.toLinearEquiv.apply_symm_apply
    rw [h, LinearMap.toMatrix_one]
  have hS (g : G) : S g * S g⁻¹ = 1 := by
    change LinearMap.toMatrix d d (σ g) * LinearMap.toMatrix d d (σ g⁻¹) = 1
    rw [← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel, map_one, LinearMap.toMatrix_one]
  have hI (g : G) : P * R g = (χ g : k) • S g * P := by
    have h := congrArg (LinearMap.toMatrix b d) (e.isIntertwining' g)
    change LinearMap.toMatrix b d (e.toLinearMap.comp (ρ g)) =
      LinearMap.toMatrix b d (((χ g : k) • σ g).comp e.toLinearMap) at h
    rw [LinearMap.toMatrix_comp b b d, LinearMap.toMatrix_comp b d d, map_smul] at h
    exact h
  have hm (g : G) : P * R g * Q * S g⁻¹ = (χ g : k) • (1 : Matrix (Fin 2) (Fin 2) k) := by
    have h : S g * P * Q * S g⁻¹ = 1 := by rw [mul_assoc (S g), hPQ, mul_one, hS]
    rw [hI, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, h]
  have hc : Continuous (fun g : G => (χ g : k)) := by
    have h : Continuous fun g => P * R g * Q * S g⁻¹ :=
      ((continuous_const.mul hρ).mul continuous_const).mul (hσ.comp continuous_inv)
    refine (h.matrix_elem 0 0).congr fun g => ?_
    rw [hm, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hci := hc.comp (continuous_inv : Continuous (Inv.inv : G → G))
  change Continuous (fun g : G => (χ g⁻¹ : k)) at hci
  simp only [map_inv] at hci
  exact Units.continuous_iff.mpr ⟨hc, hci⟩

#print axioms irreducible_restriction_of_no_quadraticSelfTwist
#print axioms continuous_scalarTwist_character_of_equiv

#print axioms exists_quadraticSelfTwist_of_reducible_restriction

end
end Paper60
