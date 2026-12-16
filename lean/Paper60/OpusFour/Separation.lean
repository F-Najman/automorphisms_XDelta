import Paper60.Table1Row21.Normality

/-! # Separating two diamond eigenspaces by powers of Frobenius, general form

Linear algebra for the normality step of an index-two subgroup `Δ` at a good prime `p`. `G`, `H`,
`ε` and `E` are commuting endomorphisms of a vector space over a field of characteristic zero, with

* `G² − HG + pE = 0` (Eichler–Shimura; `E = ⟨p⟩` is `1` if `p ∈ Δ` and `ε` if `p ∉ Δ`);
* `ε² = 1`;
* `H = 0` on the eigenspace `ε = −1`;
* `∏_{c ∈ cs} (H − c) = 0` on the eigenspace `ε = 1`, for a list `cs` of integers with `p ∤ c²`.

Write `W = G²` and `s = ±1` for the value of `E` on `ε = −1`.

* On `ε = −1`, `W = −ps`.
* On `ε = 1`, `E = 1` and `W² − (c² − 2p)W + p² = (H − c)(H + c)W + (G² + HG + p)(G² − HG + p)`,
  so `∏_c (W² − (c² − 2p)W + p²)` vanishes there (`plus_annihilator`).
* A root `t` of `W² − (c² − 2p)W + p²` with `t^k = (−ps)^k` would make `±t/p` a root of unity
  whose trace is `(c² − 2p)/p`, so `p ∣ c²` (`isCoprime_quad_pow`).

Hence `W^k − (−ps)^k` vanishes on `ε = −1` and is invertible on `ε = 1`, and every endomorphism
commuting with `G^k` commutes with `ε` (`commute_of_plus_roots`). The group version
`commute_of_frobenius_equivariant` is the form used with a faithful Frobenius-equivariant
representation. This covers both signs of `χ(p)` and products of several plus factors, e.g.
`X² − 4` at levels 40 and 60, `(X − 8)(X² − 4)` at 56 and `(X² − 4)(X² − 36)` at 120. -/

namespace Paper60.OpusFour.Separation

open Polynomial Paper60.Row48Hecke.Normality Paper60.Row72Hecke.Normality

/-- The quadratic satisfied by `W = G²` where `H = c` and `E = 1`. -/
noncomputable def quadW (K : Type*) [Field K] (p : ℕ) (c : ℤ) : K[X] :=
  X ^ 2 - C (((c ^ 2 - 2 * p : ℤ)) : K) * X + C ((p : K) ^ 2)

/-- **No common power with `∓p`.** If `p ∤ c²` and `s = ±1`, the roots of `quadW p c` have no
positive power equal to the same power of `−ps`. -/
theorem isCoprime_quad_pow (K : Type*) [Field K] [CharZero K] (p : ℕ) (hp : 0 < p) (c : ℤ)
    (hpc : ¬ (p : ℤ) ∣ c ^ 2) (s : ℤ) (hs : s = 1 ∨ s = -1) {k : ℕ} (hk : 0 < k) :
    IsCoprime (quadW K p c) (X ^ k - C ((-((p : K) * s)) ^ k)) := by
  have hpa : ¬ (p : ℤ) ∣ c ^ 2 - 2 * p := fun h ↦
    hpc (by simpa using h.add (dvd_mul_left (p : ℤ) 2))
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr fun t ↦ ?_
  by_cases ht : aeval t (quadW K p c) = 0
  · right
    have ht' : t ^ 2 - ((c ^ 2 - 2 * p : ℤ) : L) * t + (p : L) ^ 2 = 0 := by
      simpa only [quadW, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, map_intCast,
        map_natCast] using ht
    simp only [map_sub, map_pow, aeval_X, map_neg, map_mul, map_natCast, map_intCast]
    refine sub_ne_zero.mpr fun h ↦ ?_
    rcases hs with rfl | rfl
    · refine not_pow_eq_prime_pow (L := L) p hp (c ^ 2 - 2 * p) hpa hk (t := -t) ?_ ?_
      · rw [neg_pow t, h, Int.cast_one, mul_one, neg_pow (p : L), ← mul_assoc, ← mul_pow]
        norm_num
      · push_cast at ht' ⊢
        linear_combination ht'
    · refine not_pow_eq_prime_pow (L := L) p hp (-(c ^ 2 - 2 * p)) (by rwa [Int.dvd_neg]) hk
        (t := t) ?_ ?_
      · rw [h]
        push_cast
        ring
      · push_cast at ht' ⊢
        linear_combination ht'
  · left
    exact ht

theorem isCoprime_prod_quad_pow (K : Type*) [Field K] [CharZero K] (p : ℕ) (hp : 0 < p)
    (cs : List ℤ) (hpc : ∀ c ∈ cs, ¬ (p : ℤ) ∣ c ^ 2) (s : ℤ) (hs : s = 1 ∨ s = -1) {k : ℕ}
    (hk : 0 < k) :
    IsCoprime (cs.map (quadW K p)).prod (X ^ k - C ((-((p : K) * s)) ^ k)) := by
  induction cs with
  | nil => exact isCoprime_one_left
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons]
    exact (isCoprime_quad_pow K p hp c (hpc c (by simp)) s hs hk).mul_left
      (ih fun c hc ↦ hpc c (List.mem_cons_of_mem _ hc))

/-- In a commutative ring, `∏ (X_c + a Y_c) ≡ ∏ X_c` modulo `a`. -/
theorem prod_add_mul_eq {R ι : Type*} [CommRing R] (a : R) (f g : ι → R) (l : List ι) :
    ∃ r : R, (l.map fun i ↦ f i + a * g i).prod = (l.map f).prod + a * r := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons i l ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨g i * (l.map f).prod + f i * r + a * g i * r, ?_⟩
    rw [List.map_cons, List.prod_cons, hr, List.map_cons, List.prod_cons]
    ring

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

omit [CharZero K] in
/-- **Plus annihilator.** On `ε = 1`, `∏_c quadW p c` vanishes at `W = G²`. -/
theorem plus_annihilator (p : ℕ) (cs : List ℤ) (G H ε E : Module.End K V)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hE : E = 1 ∨ E = ε) (hq : G ^ 2 - H * G + (p : Module.End K V) * E = 0)
    (hplus : ∀ x, ε x = x → (cs.map fun c : ℤ ↦ H - (c : Module.End K V)).prod x = 0)
    (x : V) (hx : ε x = x) : aeval (G ^ 2) (cs.map (quadW K p)).prod x = 0 := by
  let _ : CommRing (commAlg G H ε) := commAlgCommRing hGH hGε hHε
  let g : commAlg G H ε := ⟨G, mem_commAlg (by simp)⟩
  let h : commAlg G H ε := ⟨H, mem_commAlg (by simp)⟩
  let a : commAlg G H ε := g ^ 2 - h * g + (p : commAlg G H ε)
  have hEx : E x = x := by
    rcases hE with rfl | rfl
    · rfl
    · exact hx
  have hax : (a : Module.End K V) x = 0 := by
    have e := LinearMap.congr_fun hq x
    change (G ^ 2 - H * G + (p : Module.End K V) : Module.End K V) x = 0
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply,
      mul_apply_eq_comp, natCast_apply_eq_smul, hEx] at e ⊢
    exact e
  -- each quadratic factor, in the commutative algebra
  have hfac (c : ℤ) : aeval (g ^ 2) (quadW K p c) =
      (h - c) * ((h + c) * g ^ 2) + a * (g ^ 2 + h * g + p) := by
    simp only [quadW, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one]
    simp only [← Algebra.algebraMap_eq_smul_one, map_intCast, map_natCast]
    push_cast
    ring
  have hprod : aeval (g ^ 2) (cs.map (quadW K p)).prod =
      (cs.map fun c : ℤ ↦ (h - c) * ((h + c) * g ^ 2) + a * (g ^ 2 + h * g + p)).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun c _ ↦ hfac c
  obtain ⟨r, hr⟩ := prod_add_mul_eq a (fun c : ℤ ↦ (h - c) * ((h + c) * g ^ 2))
    (fun c ↦ g ^ 2 + h * g + p) cs
  rw [List.prod_map_mul] at hr
  have hcoe : aeval (G ^ 2) (cs.map (quadW K p)).prod =
      ((aeval (g ^ 2) (cs.map (quadW K p)).prod : commAlg G H ε) : Module.End K V) := by
    rw [Polynomial.aeval_subalgebra_coe]
    rfl
  have hHc : ((cs.map fun c : ℤ ↦ h - c).prod : Module.End K V) =
      (cs.map fun c : ℤ ↦ H - (c : Module.End K V)).prod := by
    rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
    congr 1
  rw [hcoe, hprod, hr]
  change (((cs.map fun c : ℤ ↦ h - c).prod * (cs.map fun c : ℤ ↦ (h + c) * g ^ 2).prod :
    commAlg G H ε) : Module.End K V) x +
    ((a * r : commAlg G H ε) : Module.End K V) x = 0
  have e1 : (((cs.map fun c : ℤ ↦ h - c).prod * (cs.map fun c : ℤ ↦ (h + c) * g ^ 2).prod :
      commAlg G H ε) : Module.End K V) x =
      ((((cs.map fun c : ℤ ↦ (h + c) * g ^ 2).prod * (cs.map fun c : ℤ ↦ h - c).prod :
        commAlg G H ε)) : Module.End K V) x := by rw [mul_comm]
  have e2 : ((a * r : commAlg G H ε) : Module.End K V) x =
      ((r * a : commAlg G H ε) : Module.End K V) x := by rw [mul_comm]
  rw [e1, e2, Subalgebra.coe_mul, Subalgebra.coe_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    hHc, hplus x hx, hax, map_zero, map_zero, add_zero]

/-- **Separation of the diamond eigenspaces.** An endomorphism commuting with a positive power of
`G` commutes with `ε`. -/
theorem commute_of_plus_roots (p : ℕ) (hp : 0 < p) (cs : List ℤ)
    (hpc : ∀ c ∈ cs, ¬ (p : ℤ) ∣ c ^ 2) (G H ε E u : Module.End K V)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hE : E = 1 ∨ E = ε) (hq : G ^ 2 - H * G + (p : Module.End K V) * E = 0)
    (hε : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hplus : ∀ x, ε x = x → (cs.map fun c : ℤ ↦ H - (c : Module.End K V)).prod x = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u ε := by
  obtain ⟨s, hs, hEs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ x, ε x = -x → E x = (s : K) • x := by
    rcases hE with rfl | rfl
    · exact ⟨1, Or.inl rfl, fun x _ ↦ by simp⟩
    · exact ⟨-1, Or.inr rfl, fun x hx ↦ by simp [hx]⟩
  set W : Module.End K V := G ^ 2 with hW
  have hWε : Commute W ε := hGε.pow_left 2
  -- On ε = −1, W = −ps.
  have hB (x : V) (hx : ε x = -x) :
      (W - algebraMap K (Module.End K V) (-((p : K) * s))) x = 0 := by
    have e := LinearMap.congr_fun hq x
    have hHx : (H * G) x = 0 := by
      rw [← hGH.eq, mul_apply_eq_comp, hzero x hx, map_zero]
    rw [LinearMap.add_apply, LinearMap.sub_apply, hHx, sub_zero, mul_apply_eq_comp, hEs x hx,
      LinearMap.zero_apply, natCast_apply_eq_smul] at e
    rw [LinearMap.sub_apply, Module.algebraMap_end_apply, hW, neg_smul, sub_neg_eq_add, mul_smul,
      Nat.cast_smul_eq_nsmul]
    exact e
  obtain ⟨α, β, hab⟩ := isCoprime_prod_quad_pow K p hp cs hpc s hs hk
  let P : Module.End K V := aeval W (X ^ k - C ((-((p : K) * s)) ^ k))
  have hPε : Commute P ε := (commute_aeval hWε.symm _).symm
  refine commute_of_separating ε u P (aeval W β) two_ne_zero hε hPε
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    obtain ⟨M, hM⟩ : (X - C (-((p : K) * s))) ∣ X ^ k - C ((-((p : K) * s)) ^ k) := by
      rw [C_pow]
      exact sub_dvd_pow_sub_pow _ _ _
    change aeval W (X ^ k - C ((-((p : K) * s)) ^ k)) x = 0
    rw [hM, mul_comm, map_mul, mul_apply_eq_comp]
    have : aeval W (X - C (-((p : K) * s))) =
        W - algebraMap K (Module.End K V) (-((p : K) * s)) := by
      simp only [map_sub, aeval_X, aeval_C]
    rw [this, hB x hx, map_zero]
  · intro x hx
    have e := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      mul_apply_eq_comp,
      plus_annihilator p cs G H ε E hGH hGε hHε hE hq hplus x hx, map_zero, zero_add,
      one_apply_eq_self] at e
    exact e
  · have hP : P = aeval (W ^ k) (X - C ((-((p : K) * s)) ^ k)) := by
      simp [P, map_sub, aeval_X_pow, aeval_X]
    rw [hP]
    apply commute_aeval
    rw [hW, ← pow_mul, mul_comm, pow_mul]
    exact hu.pow_right 2

omit [CharZero K] in
private theorem equivariant_power {Γ : Type*} [Group Γ] (F : Module.End K V)
    (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ)
    (heq : ∀ g, F * ρ g = ρ (σ g) * F) (n : ℕ) (g : Γ) :
    F ^ n * ρ g = ρ (σ^[n] g) * F ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, heq, mul_assoc, Function.iterate_succ_apply']

/-- **Centrality of the deck element in a Frobenius-equivariant faithful action.** -/
theorem commute_of_frobenius_equivariant {Γ : Type*} [Group Γ] [Finite Γ]
    (p : ℕ) (hp : 0 < p) (cs : List ℤ) (hpc : ∀ c ∈ cs, ¬ (p : ℤ) ∣ c ^ 2)
    (G H ε E : Module.End K V) (ρ : Γ →* Module.End K V) (σ : Γ ≃* Γ) (δ₀ : Γ)
    (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hE : E = 1 ∨ E = ε) (hq : G ^ 2 - H * G + (p : Module.End K V) * E = 0)
    (hε2 : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hplus : ∀ x, ε x = x → (cs.map fun c : ℤ ↦ H - (c : Module.End K V)).prod x = 0)
    (hδ : ρ δ₀ = ε ∨ ρ δ₀ = -ε) (g : Γ) : Commute g δ₀ := by
  let e : Equiv.Perm Γ := σ.toEquiv
  have hm : 0 < orderOf e := orderOf_pos e
  have hper : σ^[orderOf e] g = g := by
    have hp' := congrArg (fun t : Equiv.Perm Γ ↦ t g) (pow_orderOf_eq_one e)
    simp only [Equiv.Perm.coe_pow, Equiv.Perm.one_apply] at hp'
    exact hp'
  have hcomm : Commute (ρ g) (G ^ orderOf e) := by
    have h := equivariant_power G ρ σ heq (orderOf e) g
    rw [hper] at h
    exact h.symm
  have hcd := commute_of_plus_roots p hp cs hpc G H ε E (ρ g) hGH hGε hHε hE hq hε2 hzero hplus
    hm hcomm
  have hcd' : Commute (ρ g) (ρ δ₀) := by
    rcases hδ with h | h
    · rw [h]; exact hcd
    · rw [h]; exact hcd.neg_right
  apply hfaith
  rw [map_mul, map_mul]
  exact hcd'.eq

/-! ### The four rows with a vanishing minus trace

The packet `eta.json` and `spectra.tsv` predict, at the good prime `p` of each row, `T_p = 0` on the
minus space and the listed annihilator on the plus space. These corollaries only record the
separation step: the Hecke identities themselves are separate inputs. -/

section Rows

variable {Γ : Type*} [Group Γ] [Finite Γ] (G H ε : Module.End K V) (ρ : Γ →* Module.End K V)
  (σ : Γ ≃* Γ) (δ₀ : Γ)

omit [CharZero K] [Finite Γ] in
theorem prod_two (a b : ℤ) :
    (([a, b] : List ℤ).map fun c : ℤ ↦ H - (c : Module.End K V)).prod =
      (H - (a : Module.End K V)) * (H - (b : Module.End K V)) := by
  simp

/-- Table 1 row 29 (level 60) and row 38 (level 120) use `p = 13 ∉ Δ`, so `E = ε`. Row 29: plus
annihilator `X² − 4`. -/
theorem row29_commute (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 13 * ε = 0) (hε2 : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hplus : ∀ x, ε x = x → (H ^ 2 - 4 : Module.End K V) x = 0)
    (hδ : ρ δ₀ = ε ∨ ρ δ₀ = -ε) (g : Γ) : Commute g δ₀ := by
  refine commute_of_frobenius_equivariant 13 (by norm_num) [2, -2] (by decide) G H ε ε ρ σ δ₀
    hfaith heq hGH hGε hHε (Or.inr rfl) (by exact_mod_cast hq) hε2 hzero (fun x hx ↦ ?_) hδ g
  rw [prod_two, ← hplus x hx]
  congr 1
  push_cast
  noncomm_ring
  simp only [zsmul_eq_mul]
  norm_num

/-- Table 1 row 15 (level 40): `p = 13 ∈ Δ`, so `E = 1`; plus annihilator `X² − 4`. -/
theorem row15_commute (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 13 = 0) (hε2 : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hplus : ∀ x, ε x = x → (H ^ 2 - 4 : Module.End K V) x = 0)
    (hδ : ρ δ₀ = ε ∨ ρ δ₀ = -ε) (g : Γ) : Commute g δ₀ := by
  refine commute_of_frobenius_equivariant 13 (by norm_num) [2, -2] (by decide) G H ε 1 ρ σ δ₀
    hfaith heq hGH hGε hHε (Or.inl rfl) (by rw [mul_one]; exact_mod_cast hq) hε2 hzero
    (fun x hx ↦ ?_) hδ g
  rw [prod_two, ← hplus x hx]
  congr 1
  push_cast
  noncomm_ring
  simp only [zsmul_eq_mul]
  norm_num

/-- Table 1 row 28 (level 56): `p = 19 ∈ Δ`, so `E = 1`; plus annihilator `(X − 8)(X² − 4)`. -/
theorem row28_commute (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 19 = 0) (hε2 : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hplus : ∀ x, ε x = x → ((H - 8) * (H ^ 2 - 4) : Module.End K V) x = 0)
    (hδ : ρ δ₀ = ε ∨ ρ δ₀ = -ε) (g : Γ) : Commute g δ₀ := by
  refine commute_of_frobenius_equivariant 19 (by norm_num) [8, 2, -2] (by decide) G H ε 1 ρ σ δ₀
    hfaith heq hGH hGε hHε (Or.inl rfl) (by rw [mul_one]; exact_mod_cast hq) hε2 hzero
    (fun x hx ↦ ?_) hδ g
  rw [← hplus x hx]
  congr 1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  push_cast
  noncomm_ring

/-- Table 1 row 38 (level 120): `p = 13 ∉ Δ`, so `E = ε`; plus annihilator
`(X² − 4)(X² − 36)`. -/
theorem row38_commute (hfaith : Function.Injective ρ) (heq : ∀ g, G * ρ g = ρ (σ g) * G)
    (hGH : Commute G H) (hGε : Commute G ε) (hHε : Commute H ε)
    (hq : G ^ 2 - H * G + 13 * ε = 0) (hε2 : ε ^ 2 = 1)
    (hzero : ∀ x, ε x = -x → H x = 0)
    (hplus : ∀ x, ε x = x → ((H ^ 2 - 4) * (H ^ 2 - 36) : Module.End K V) x = 0)
    (hδ : ρ δ₀ = ε ∨ ρ δ₀ = -ε) (g : Γ) : Commute g δ₀ := by
  refine commute_of_frobenius_equivariant 13 (by norm_num) [2, -2, 6, -6] (by decide) G H ε ε ρ σ
    δ₀ hfaith heq hGH hGε hHε (Or.inr rfl) (by exact_mod_cast hq) hε2 hzero (fun x hx ↦ ?_) hδ g
  rw [← hplus x hx]
  congr 1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  push_cast
  noncomm_ring
  simp only [zsmul_eq_mul]
  norm_num

end Rows

end Paper60.OpusFour.Separation

#print axioms Paper60.OpusFour.Separation.isCoprime_quad_pow
#print axioms Paper60.OpusFour.Separation.plus_annihilator
#print axioms Paper60.OpusFour.Separation.commute_of_plus_roots
#print axioms Paper60.OpusFour.Separation.commute_of_frobenius_equivariant
#print axioms Paper60.OpusFour.Separation.row29_commute
#print axioms Paper60.OpusFour.Separation.row15_commute
#print axioms Paper60.OpusFour.Separation.row28_commute
#print axioms Paper60.OpusFour.Separation.row38_commute
