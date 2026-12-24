import SFCMSplit

/-! # SFCMSix: the conductor `𝔣 = (6)` of `ℚ(√-3)` (s2)

For `K = ℚ(√-3)` and `𝔣 = (2) ∩ (3) = (6)`, at most one allowed finite part is compatible with the units
(`unique_six`). Via CRT, `(𝓞/𝔣)ˣ = (𝓞/2)ˣ × (𝓞/3)ˣ` with `(𝓞/2)ˣ = ⟨ζ₃⟩` (order 3) and `(𝓞/3)ˣ = ⟨-1, ζ₃⟩`
(order 6). Primitivity forces both components of `ρ` to be nontrivial on `ζ₃`; compatibility
`ρ(ζ₃) = σ(ζ₃)` then forces both values to be `σ(ζ₃)⁻¹`; the value on `-1 ∈ (𝓞/3)ˣ` is the value of the
prescribed Dirichlet character at `5`. (Hecke-character side of: one CM newform of level 108.)
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Paper60.SFCM
open NumberField Ideal Paper60.CMBridgeWork Paper60.CMBridgeWork.IdealCharacters
open Paper60.CMBridgeWork.DimensionBridge TauCeti
open scoped NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-- `3` is not a unit of `𝓞_K`. -/
theorem three_not_dvd_one : ¬ ∃ v : 𝓞 K, 3 * v = 1 := by
  rintro ⟨v, hv⟩
  have h := congrArg (algebraMap (𝓞 K) K) hv
  rw [map_mul, map_one, map_ofNat] at h
  have hK : algebraMap (𝓞 K) K v = algebraMap ℚ K (1 / 3) := by
    rw [map_div₀, map_one, map_ofNat]
    field_simp
    linear_combination h
  have hint : IsIntegral ℤ (algebraMap ℚ K (1 / 3)) := hK ▸ RingOfIntegers.isIntegral_coe v
  have hq : IsIntegral ℤ (1 / 3 : ℚ) := isIntegral_algebraMap_iff.mp hint
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hn' : (n : ℚ) = 1 / 3 := by simpa using hn
  have h2 : ((3 * n : ℤ) : ℚ) = 1 := by push_cast; rw [hn']; norm_num
  have : (3 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

variable {z : 𝓞 K}

theorem zeta_sub_one_not_mem3 (hz : z ^ 2 + z + 1 = 0) : z - 1 ∉ span {(3 : 𝓞 K)} := by
  intro hm
  obtain ⟨y, hy⟩ := mem_span_singleton'.mp hm
  apply three_not_dvd_one (K := K)
  -- (z-1)^2 = -3 z, so 9 y^2 = -3 z, so 3 y^2 = -z and 3 (-y^2 z^2) = z^3 = 1
  have h3 := zeta_cube hz
  have hy2 : (3 : 𝓞 K) * (3 * y ^ 2 + z) = 0 := by
    linear_combination (y * 3 + (z - 1)) * hy + hz
  have hy3 : 3 * y ^ 2 + z = 0 := by
    rcases mul_eq_zero.mp hy2 with h | h
    · exact absurd h (by norm_num)
    · exact h
  exact ⟨-(y ^ 2 * z ^ 2), by linear_combination (-(z ^ 2)) * hy3 + h3⟩

theorem three_not_mem_two : (3 : 𝓞 K) ∉ span {(2 : 𝓞 K)} := by
  intro hm
  obtain ⟨y, hy⟩ := mem_span_singleton'.mp hm
  exact two_not_dvd_one (K := K) ⟨y - 1, by linear_combination hy⟩

theorem neg_two_not_mem_three : (-1 - 1 : 𝓞 K) ∉ span {(3 : 𝓞 K)} := by
  intro hm
  obtain ⟨y, hy⟩ := mem_span_singleton'.mp hm
  exact three_not_dvd_one (K := K) ⟨y + 1, by linear_combination hy⟩

/-- If `ρ` and `ρ'` agree on a set generating the group, they agree. -/
theorem closure_top_of_dvd {G : Type*} [Group G] [Finite G] (s : Set G) (n : ℕ)
    (hn : Nat.card G = n) (hd : n ∣ Nat.card (Subgroup.closure s)) : Subgroup.closure s = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  have h1 : Nat.card (Subgroup.closure s) ∣ n := by
    rw [← hn]; exact Subgroup.card_subgroup_dvd_card _
  exact (Nat.dvd_antisymm h1 hd).trans hn.symm

theorem red_val (f : Ideal (𝓞 K)) (u : (𝓞 K)ˣ) :
    ((red f u : (𝓞 K ⧸ f)ˣ) : 𝓞 K ⧸ f) = Ideal.Quotient.mk f (u : 𝓞 K) := rfl

theorem reduce_red {f g : Ideal (𝓞 K)} (h : f ≤ g) (u : (𝓞 K)ˣ) : reduce h (red f u) = red g u :=
  Units.ext (Ideal.Quotient.factor_mk h _)

theorem red_eq_one_iff (f : Ideal (𝓞 K)) (u : (𝓞 K)ˣ) : red f u = 1 ↔ (u : 𝓞 K) - 1 ∈ f := by
  rw [← Units.val_eq_one, red_val, ← map_one (Ideal.Quotient.mk f), Ideal.Quotient.eq]

theorem cube_roots {x y w : ℂˣ} (hx : x ^ 3 = 1) (hy : y ^ 3 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hw1 : w ≠ 1) (hxy : x * y = w) : x = w⁻¹ := by
  have hx' : (x : ℂ) ^ 2 + x + 1 = 0 := by
    have h : ((x : ℂ) - 1) * ((x : ℂ) ^ 2 + x + 1) = 0 := by
      have := congrArg Units.val hx
      push_cast at this
      linear_combination this
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (Units.ext (by simpa [sub_eq_zero] using h)) hx1
    · exact h
  have hy' : (y : ℂ) ^ 2 + y + 1 = 0 := by
    have h : ((y : ℂ) - 1) * ((y : ℂ) ^ 2 + y + 1) = 0 := by
      have := congrArg Units.val hy
      push_cast at this
      linear_combination this
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (Units.ext (by simpa [sub_eq_zero] using h)) hy1
    · exact h
  have hxyv : (x : ℂ) * y = w := by have := congrArg Units.val hxy; push_cast at this; exact this
  have hxy_eq : (x : ℂ) = y := by
    have h : ((x : ℂ) - y) * ((x : ℂ) + y + 1) = 0 := by linear_combination hx' - hy'
    rcases mul_eq_zero.mp h with h | h
    · linear_combination h
    · exfalso
      apply hw1
      apply Units.ext
      rw [Units.val_one, ← hxyv]
      linear_combination (x : ℂ) * h - hx'
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  rw [Units.val_mul, Units.val_one, ← hxyv, ← hxy_eq]
  have := congrArg Units.val hx
  push_cast at this
  linear_combination this

variable {N : ℕ} [NeZero N] {D : ℕ}

/-- **At most one compatible finite part at the conductor `(6)`.** -/
theorem unique_six (σ : K →+* ℂ) (hz : z ^ 2 + z + 1 = 0)
    (P : Ideal (𝓞 K)) (hzP : z - 1 ∈ P) (h3P : span {(3 : 𝓞 K)} ≤ P)
    (hcP : Nat.card (𝓞 K ⧸ P)ˣ = 2) (h2P : (2 : 𝓞 K) ∉ P)
    (hc2 : Nat.card (𝓞 K ⧸ span {(2 : 𝓞 K)})ˣ = 3) (hc3 : Nat.card (𝓞 K ⧸ span {(3 : 𝓞 K)})ˣ = 6)
    (h : absNorm (span {(2 : 𝓞 K)} ⊓ span {(3 : 𝓞 K)}) ∣ N) (χ : (ZMod N)ˣ →* ℂˣ)
    (v5 : (ZMod N)ˣ) (hv5 : (v5 : ZMod N) = 5) :
    Nat.card {ρ : Allowed h D χ // Compatible σ ρ.val} ≤ 1 := by
  classical
  set I2 := span {(2 : 𝓞 K)} with hI2
  set I3 := span {(3 : 𝓞 K)} with hI3
  set f := I2 ⊓ I3 with hf
  have hI20 : I2 ≠ ⊥ := by rw [hI2, Ne, span_singleton_eq_bot]; exact two_ne_zero
  have hI30 : I3 ≠ ⊥ := by rw [hI3, Ne, span_singleton_eq_bot]; norm_num
  have : Finite (𝓞 K ⧸ I2) := Ring.HasFiniteQuotients.finiteQuotient hI20
  have : Finite (𝓞 K ⧸ I3) := Ring.HasFiniteQuotients.finiteQuotient hI30
  have cop : IsCoprime I2 I3 := by
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff_one]
    have h1 : (1 : 𝓞 K) = 3 - 2 := by norm_num
    rw [h1]
    exact Submodule.sub_mem _ (Ideal.mem_sup_right (mem_span_singleton_self _))
      (Ideal.mem_sup_left (mem_span_singleton_self _))
  let e := Ideal.quotientInfEquivQuotientProd I2 I3 cop
  let E : (𝓞 K ⧸ f)ˣ ≃* (𝓞 K ⧸ I2)ˣ × (𝓞 K ⧸ I3)ˣ :=
    (Units.mapEquiv e.toMulEquiv).trans MulEquiv.prodUnits
  let r2 := reduce (show f ≤ I2 from inf_le_left)
  let r3 := reduce (show f ≤ I3 from inf_le_right)
  have hE : ∀ x, E x = (r2 x, r3 x) := by
    intro x
    apply Prod.ext <;> apply Units.ext
    · change (e x.val).fst = Ideal.Quotient.factor _ x.val
      rw [Ideal.quotientInfEquivQuotientProd_fst]
    · change (e x.val).snd = Ideal.Quotient.factor _ x.val
      rw [Ideal.quotientInfEquivQuotientProd_snd]
  let u := zetaUnit hz
  let ζ2 := red I2 u
  let ζ3 := red I3 u
  -- the parts of a finite character
  let part2 : FinPart f → ((𝓞 K ⧸ I2)ˣ →* ℂˣ) := fun ρ =>
    ρ.comp (E.symm.toMonoidHom.comp (MonoidHom.inl _ _))
  let part3 : FinPart f → ((𝓞 K ⧸ I3)ˣ →* ℂˣ) := fun ρ =>
    ρ.comp (E.symm.toMonoidHom.comp (MonoidHom.inr _ _))
  have hsplit : ∀ (ρ : FinPart f) x, ρ x = part2 ρ (r2 x) * part3 ρ (r3 x) := by
    intro ρ x
    have hx : x = E.symm ((r2 x, 1) * (1, r3 x)) := by
      rw [Prod.mk_mul_mk, mul_one, one_mul, ← hE, MulEquiv.symm_apply_apply]
    conv_lhs => rw [hx, map_mul, map_mul]
    rfl
  -- orders
  have hz3 : u ^ 3 = 1 := zetaUnit_cube hz
  have hζ2ne : ζ2 ≠ 1 := by
    rw [Ne, red_eq_one_iff]; exact zeta_sub_one_not_mem hz
  have hζ3ne : ζ3 ≠ 1 := by
    rw [Ne, red_eq_one_iff]; exact zeta_sub_one_not_mem3 hz
  have hζ2o : orderOf ζ2 = 3 := orderOf_eq_prime (by rw [← map_pow, hz3, map_one]) hζ2ne
  have hζ3o : orderOf ζ3 = 3 := orderOf_eq_prime (by rw [← map_pow, hz3, map_one]) hζ3ne
  have hm1ne : (-1 : (𝓞 K ⧸ I3)ˣ) ≠ 1 := by
    intro he
    have := congrArg Units.val he
    simp only [Units.val_neg, Units.val_one] at this
    apply neg_two_not_mem_three (K := K)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_neg, map_one]
    rw [this, sub_self]
  have hm1o : orderOf (-1 : (𝓞 K ⧸ I3)ˣ) = 2 := orderOf_eq_prime (by simp) hm1ne
  have hcl2 : Subgroup.closure {ζ2} = ⊤ := by
    refine closure_top_of_dvd _ 3 hc2 ?_
    rw [← hζ2o]
    exact Subgroup.orderOf_dvd_natCard _ (Subgroup.subset_closure rfl)
  have hcl3 : Subgroup.closure {(-1 : (𝓞 K ⧸ I3)ˣ), ζ3} = ⊤ := by
    refine closure_top_of_dvd _ 6 hc3 ?_
    have d2 : 2 ∣ Nat.card (Subgroup.closure {(-1 : (𝓞 K ⧸ I3)ˣ), ζ3}) := by
      rw [← hm1o]
      exact Subgroup.orderOf_dvd_natCard _ (Subgroup.subset_closure (by simp))
    have d3 : 3 ∣ Nat.card (Subgroup.closure {(-1 : (𝓞 K ⧸ I3)ˣ), ζ3}) := by
      rw [← hζ3o]
      exact Subgroup.orderOf_dvd_natCard _ (Subgroup.subset_closure (by simp))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 d3
  -- (𝓞/3)ˣ → (𝓞/P)ˣ is onto: its image contains -1 ≠ 1
  have hm1P : (-1 : (𝓞 K ⧸ P)ˣ) ≠ 1 := by
    intro he
    have := congrArg Units.val he
    simp only [Units.val_neg, Units.val_one] at this
    apply h2P
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h2 : (2 : 𝓞 K) = 1 - (-1) := by ring
    rw [h2, map_sub, map_neg, map_one, this]
    ring
  have hred1 : reduce h3P (-1) = -1 := by
    apply Units.ext
    change Ideal.Quotient.factor h3P ((-1 : (𝓞 K ⧸ I3)ˣ) : 𝓞 K ⧸ I3) = ((-1 : (𝓞 K ⧸ P)ˣ) : 𝓞 K ⧸ P)
    simp
  have : Finite (𝓞 K ⧸ P)ˣ := Nat.finite_of_card_ne_zero (by rw [hcP]; norm_num)
  have hsurjP : Function.Surjective (reduce h3P) := by
    rw [← MonoidHom.range_eq_top]
    have hne : (reduce h3P).range ≠ ⊥ := by
      intro hb
      have hmem : reduce h3P (-1) ∈ (reduce h3P).range := ⟨-1, rfl⟩
      rw [hb, Subgroup.mem_bot, hred1] at hmem
      exact hm1P hmem
    have h1 := (Subgroup.one_lt_card_iff_ne_bot _).mpr hne
    have h2 : Nat.card (reduce h3P).range ∣ 2 := hcP ▸ Subgroup.card_subgroup_dvd_card _
    apply Subgroup.eq_top_of_card_eq
    rw [hcP]
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  -- the kernel of (𝓞/3)ˣ → (𝓞/P)ˣ is generated by ζ₃
  let k3 := (reduce h3P).ker
  have hk3 : Nat.card k3 = 3 := by
    have h1 := Subgroup.card_mul_index k3
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurjP, Subgroup.card_top, hcP, hc3] at h1
    omega
  have hζ3k : ζ3 ∈ k3 := by
    rw [MonoidHom.mem_ker]
    change reduce h3P (red I3 u) = 1
    rw [reduce_red, red_eq_one_iff]
    exact hzP
  have hcl3k : Subgroup.closure {ζ3} = k3 := by
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.closure_le]; simpa using hζ3k
    · rw [hk3, ← hζ3o]
      exact Nat.le_of_dvd (Nat.card_pos) (Subgroup.orderOf_dvd_natCard _ (Subgroup.subset_closure rfl))
  -- facts about compatible allowed characters
  have hEu : r2 (red f u) = ζ2 ∧ r3 (red f u) = ζ3 := ⟨reduce_red _ u, reduce_red _ u⟩
  have hint : r2 (integers h v5) = 1 ∧ r3 (integers h v5) = -1 := by
    have hn : ((5 : ℤ) : ZMod N) = v5.val := by rw [hv5]; norm_num
    have hv := integers_apply h v5 5 hn
    constructor
    · refine (reduce_eq_one_iff _ _ ((5 : ℤ) : 𝓞 K) hv.symm).mpr ?_
      exact mem_span_singleton'.mpr ⟨2, by push_cast; norm_num⟩
    · apply Units.ext
      change Ideal.Quotient.factor _ (integers h v5).val = _
      rw [hv, Ideal.Quotient.factor_mk, Units.val_neg, Units.val_one, ← map_one (Ideal.Quotient.mk I3),
        ← map_neg, Ideal.Quotient.eq]
      exact mem_span_singleton'.mpr ⟨2, by push_cast; norm_num⟩
  have key : ∀ ρ : {ρ : Allowed h D χ // Compatible σ ρ.val},
      part2 ρ.val.val ζ2 = (arch σ u)⁻¹ ∧ part3 ρ.val.val ζ3 = (arch σ u)⁻¹ ∧
      part3 ρ.val.val (-1) = ρ.val.val (integers h v5) := by
    intro ρ
    have hex := (exact_iff_kernel ρ.val.val).mp ρ.val.property.1
    -- nontrivial at 2
    have hne2 : part2 ρ.val.val ζ2 ≠ 1 := by
      intro h1
      have htriv : part2 ρ.val.val = 1 :=
        MonoidHom.eq_of_eqOn_dense hcl2 (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; simpa using h1)
      have := hex I3 inf_le_right (by
        intro x hx
        rw [MonoidHom.mem_ker, hsplit, htriv]
        change r3 x = 1 at hx
        rw [hx, map_one, MonoidHom.one_apply, mul_one])
      apply three_not_mem_two (K := K)
      have h3 : (3 : 𝓞 K) ∈ f := by rw [← this]; exact mem_span_singleton_self _
      exact (Ideal.mem_inf.mp h3).1
    -- nontrivial at √-3
    have hne3 : part3 ρ.val.val ζ3 ≠ 1 := by
      intro h1
      have htriv : ∀ y ∈ k3, part3 ρ.val.val y = 1 := by
        intro y hy
        rw [← hcl3k] at hy
        refine Subgroup.closure_induction (p := fun y _ => part3 ρ.val.val y = 1) ?_ ?_ ?_ ?_ hy
        · intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact h1
        · exact map_one _
        · intro a b _ _ ha hb; rw [map_mul, ha, hb, mul_one]
        · intro a _ ha; rw [map_inv, ha, inv_one]
      have hfg : f ≤ I2 ⊓ P := inf_le_inf_left _ h3P
      have := hex (I2 ⊓ P) hfg (by
        intro x hx
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val
        have hx' := (reduce_eq_one_iff hfg x a ha).mp hx
        have hx2 : r2 x = 1 := (reduce_eq_one_iff _ x a ha).mpr (Ideal.mem_inf.mp hx').1
        have hx3 : r3 x ∈ k3 := by
          rw [MonoidHom.mem_ker]
          obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (r3 x).val
          refine (reduce_eq_one_iff h3P (r3 x) b hb).mpr ?_
          have hb' : Ideal.Quotient.mk I3 b = Ideal.Quotient.mk I3 a := by
            rw [hb]
            change Ideal.Quotient.factor (show f ≤ I3 from inf_le_right) x.val = _
            rw [← ha, Ideal.Quotient.factor_mk]
          have hab := Ideal.Quotient.eq.mp hb'
          have : b - 1 = (b - a) + (a - 1) := by ring
          rw [this]
          exact P.add_mem (h3P hab) (Ideal.mem_inf.mp hx').2
        rw [MonoidHom.mem_ker, hsplit, hx2, map_one, htriv _ hx3, mul_one])
      apply zeta_sub_one_not_mem3 hz
      have h2z : (2 : 𝓞 K) * (z - 1) ∈ f := by
        rw [← this]
        exact Ideal.mem_inf.mpr ⟨Ideal.mul_mem_right _ _ (mem_span_singleton_self _),
          Ideal.mul_mem_left _ _ hzP⟩
      obtain ⟨y, hy⟩ := mem_span_singleton'.mp (Ideal.mem_inf.mp h2z).2
      exact mem_span_singleton'.mpr ⟨z - 1 - y, by linear_combination -hy⟩
    have hc := ρ.property u
    rw [hsplit, hEu.1, hEu.2] at hc
    have h23 : part2 ρ.val.val ζ2 ^ 3 = 1 := by rw [← map_pow, ← hζ2o, pow_orderOf_eq_one, map_one]
    have h33 : part3 ρ.val.val ζ3 ^ 3 = 1 := by rw [← map_pow, ← hζ3o, pow_orderOf_eq_one, map_one]
    have hw1 : arch σ u ≠ 1 := arch_ne_one σ hz
    refine ⟨cube_roots h23 h33 hne2 hne3 hw1 hc, ?_, ?_⟩
    · have := cube_roots h33 h23 hne3 hne2 hw1 (by rw [mul_comm]; exact hc)
      exact this
    · rw [hsplit, hint.1, hint.2, map_one, one_mul]
  -- uniqueness
  have hsub : Subsingleton {ρ : Allowed h D χ // Compatible σ ρ.val} := by
    constructor
    intro ρ ρ'
    obtain ⟨a2, a3, am⟩ := key ρ
    obtain ⟨b2, b3, bm⟩ := key ρ'
    have e2 : part2 ρ.val.val = part2 ρ'.val.val :=
      MonoidHom.eq_of_eqOn_dense hcl2 (by intro x hx; rw [Set.mem_singleton_iff.mp hx, a2, b2])
    have hint' : ρ.val.val (integers h v5) = ρ'.val.val (integers h v5) := by
      have h1 := DFunLike.congr_fun ρ.val.property.2 v5
      have h2 := DFunLike.congr_fun ρ'.val.property.2 v5
      simp only [MonoidHom.comp_apply] at h1 h2
      rw [h1, h2]
    have e3 : part3 ρ.val.val = part3 ρ'.val.val := by
      refine MonoidHom.eq_of_eqOn_dense hcl3 ?_
      intro x hx
      rcases hx with hx | hx
      · rw [hx, am, bm, hint']
      · rw [Set.mem_singleton_iff.mp hx, a3, b3]
    apply Subtype.ext
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    rw [hsplit, hsplit ρ'.val.val, e2, e3]
  have hc := Nat.card_le_card_of_injective (fun _ : {ρ : Allowed h D χ // Compatible σ ρ.val} => ())
    (fun a b _ => Subsingleton.elim a b)
  simpa using hc

#print axioms unique_six

end

end Paper60.SFCM
