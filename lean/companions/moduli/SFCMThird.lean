import CheckDeltaUnits

/-! # SFCMThird: the unit condition at discriminant −3, one conductor at a time (s2)

For `K = ℚ(√-3)` and a conductor `𝔣`, Lemma 6.2 counts the finite parts `ρ` of `(𝓞_K/𝔣)ˣ` that are
primitive and have the prescribed restriction to `ℤ` (`Allowed`), and then imposes the unit condition
`ρ(u) = σ(u)` for `u ∈ 𝓞_Kˣ` (`Compatible`). The bound `B(χ)` of Prop. 6.3 drops this condition.
Here:
* `thrice`: if `𝔣 ⊆ (4)` and `2 ∣ N`, twisting by a character of `(𝓞_K/2)ˣ` that is nontrivial on
  `ζ₃` (and trivial on `ℤ`) keeps a finite part allowed, so `3 · #compatible ≤ #allowed`;
* `zero_of_mem`: if `ζ₃ - 1 ∈ 𝔣` there is no compatible finite part;
* `twice_real`: for a real character (`χ⁻¹ = χ`), inversion gives `2 · #compatible ≤ #allowed`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.SFCM
open NumberField Ideal Paper60.CMBridgeWork Paper60.CMBridgeWork.IdealCharacters
open Paper60.CMBridgeWork.DimensionBridge TauCeti GlobalNumberFields
open scoped NumberField

noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-- A primitive cube root of unity in `𝓞_K` for `K = ℚ(√-3)`. -/
theorem exists_zeta (hK : Module.finrank ℚ K = 2) (hd : discr K = -((3 : ℕ) : ℤ)) :
    ∃ z : 𝓞 K, z ^ 2 + z + 1 = 0 := by
  obtain ⟨δ, hδ⟩ := Multiquadratic.exists_sq_eq_discr hK
  rw [hd] at hδ
  norm_num at hδ
  have h : ((δ - 1) / 2) ^ 2 + (δ - 1) / 2 + 1 = 0 := by
    linear_combination hδ / 4
  have h3 : ((δ - 1) / 2) ^ 3 = 1 := by linear_combination ((δ - 1) / 2 - 1) * h
  let z : 𝓞 K := ⟨(δ - 1) / 2, IsIntegral.of_pow (by norm_num : 0 < 3)
    (by rw [h3]; exact isIntegral_one)⟩
  refine ⟨z, ?_⟩
  apply FaithfulSMul.algebraMap_injective (𝓞 K) K
  rw [map_add, map_add, map_pow, map_one, map_zero]
  exact h

/-- `2` is not a unit of `𝓞_K`. -/
theorem two_not_dvd_one : ¬ ∃ v : 𝓞 K, 2 * v = 1 := by
  rintro ⟨v, hv⟩
  have h := congrArg (algebraMap (𝓞 K) K) hv
  rw [map_mul, map_one, map_ofNat] at h
  have hK : algebraMap (𝓞 K) K v = algebraMap ℚ K (1 / 2) := by
    rw [map_div₀, map_one, map_ofNat]
    field_simp
    linear_combination h
  have hint : IsIntegral ℤ (algebraMap ℚ K (1 / 2)) := hK ▸ RingOfIntegers.isIntegral_coe v
  have hq : IsIntegral ℤ (1 / 2 : ℚ) := isIntegral_algebraMap_iff.mp hint
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  have hn' : (n : ℚ) = 1 / 2 := by simpa using hn
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; rw [hn']; norm_num
  have : (2 * n : ℤ) = 1 := by exact_mod_cast h2
  omega

variable {z : 𝓞 K}

omit [NumberField K] in
theorem zeta_cube (hz : z ^ 2 + z + 1 = 0) : z ^ 3 = 1 := by
  linear_combination (z - 1) * hz

omit [NumberField K] in
theorem zeta_unit (hz : z ^ 2 + z + 1 = 0) : z * (-z - 1) = 1 := by
  linear_combination -hz

/-- `ζ₃ ≢ 1 (mod 2)`. -/
theorem zeta_sub_one_not_mem (hz : z ^ 2 + z + 1 = 0) : z - 1 ∉ span {(2 : 𝓞 K)} := by
  intro hm
  obtain ⟨y, hy⟩ := mem_span_singleton'.mp hm
  apply two_not_dvd_one (K := K)
  refine ⟨2 * (y ^ 2 * z ^ 2 + 1), ?_⟩
  have h3 := zeta_cube hz
  -- (z - 1)^2 = -3 z and z - 1 = 2 y
  linear_combination (z ^ 2 * (2 * y + z - 1)) * hy + z ^ 2 * hz - 3 * h3

omit [NumberField K] in
theorem zeta_sq_ne (hz : z ^ 2 + z + 1 = 0) (σ : K →+* ℂ) :
    σ (z : K) ^ 2 + σ (z : K) + 1 = 0 := by
  have := congrArg (fun x : 𝓞 K => σ (x : K)) hz
  simpa using this

/-- The unit `ζ₃`. -/
def zetaUnit (hz : z ^ 2 + z + 1 = 0) : (𝓞 K)ˣ :=
  ⟨z, -z - 1, zeta_unit hz, by rw [mul_comm]; exact zeta_unit hz⟩

theorem zetaUnit_val (hz : z ^ 2 + z + 1 = 0) : ((zetaUnit hz : (𝓞 K)ˣ) : 𝓞 K) = z := rfl

theorem zetaUnit_cube (hz : z ^ 2 + z + 1 = 0) : zetaUnit hz ^ 3 = 1 :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, zetaUnit_val, Units.val_one]; exact zeta_cube hz)

theorem arch_zeta_val (σ : K →+* ℂ) (hz : z ^ 2 + z + 1 = 0) :
    ((arch σ (zetaUnit hz) : ℂˣ) : ℂ) = σ (z : K) := rfl

theorem arch_ne_one (σ : K →+* ℂ) (hz : z ^ 2 + z + 1 = 0) : arch σ (zetaUnit hz) ≠ 1 := by
  intro h
  have h1 : σ (z : K) = 1 := by
    have := congrArg Units.val h
    rwa [arch_zeta_val, Units.val_one] at this
  have h2 := zeta_sq_ne hz σ
  rw [h1] at h2
  norm_num at h2

theorem arch_ne_inv (σ : K →+* ℂ) (hz : z ^ 2 + z + 1 = 0) :
    arch σ (zetaUnit hz) ≠ (arch σ (zetaUnit hz))⁻¹ := by
  intro h
  have h1 : σ (z : K) ^ 2 = 1 := by
    have := congrArg Units.val (congrArg (fun x => x * arch σ (zetaUnit hz)) h)
    simp only [inv_mul_cancel, Units.val_mul, Units.val_one, arch_zeta_val] at this
    rw [pow_two]; exact this
  have h2 := zeta_sq_ne hz σ
  have h3 : σ (z : K) = -2 := by linear_combination h2 - h1
  rw [h3] at h1
  norm_num at h1

omit [NumberField K] in
theorem reduce_eq_one_iff {f g : Ideal (𝓞 K)} (h : f ≤ g) (x : (𝓞 K ⧸ f)ˣ) (a : 𝓞 K)
    (ha : Ideal.Quotient.mk f a = x.val) : reduce h x = 1 ↔ a - 1 ∈ g := by
  rw [← Units.val_eq_one]
  change Ideal.Quotient.factor h x.val = 1 ↔ _
  rw [← ha, Ideal.Quotient.factor_mk, ← map_one (Ideal.Quotient.mk g), Ideal.Quotient.eq]

/-- Twisting by a character of `(𝓞/2)ˣ` keeps a finite part primitive when `𝔣 ⊆ (4)`. -/
theorem exact_twist {f : Ideal (𝓞 K)} (hf4 : f ≤ span {(4 : 𝓞 K)})
    (hfP : f ≤ span {(2 : 𝓞 K)}) (lam : (𝓞 K ⧸ span {(2 : 𝓞 K)})ˣ →* ℂˣ)
    {ρ : FinPart f} (hρ : Exact ρ) (k : ℕ) :
    Exact (ρ * (lam.comp (reduce hfP)) ^ k) := by
  rw [exact_iff_kernel] at hρ ⊢
  intro g hfg hker
  have hfg' : f ≤ g ⊓ span {(2 : 𝓞 K)} := le_inf hfg hfP
  have hk : (reduce hfg').ker ≤ ρ.ker := by
    intro x hx
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val
    have h1 : a - 1 ∈ g ⊓ span {(2 : 𝓞 K)} := (reduce_eq_one_iff hfg' x a ha).mp hx
    have hg : reduce hfg x = 1 := (reduce_eq_one_iff hfg x a ha).mpr (Ideal.mem_inf.mp h1).1
    have hP : reduce hfP x = 1 := (reduce_eq_one_iff hfP x a ha).mpr (Ideal.mem_inf.mp h1).2
    have hx2 := MonoidHom.mem_ker.mp (hker (MonoidHom.mem_ker.mpr hg))
    rw [MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.comp_apply, hP, map_one, one_pow,
      mul_one] at hx2
    exact MonoidHom.mem_ker.mpr hx2
  have he := hρ _ hfg' hk
  apply le_antisymm _ hfg
  intro x hx
  have h2x : 2 * x ∈ g ⊓ span {(2 : 𝓞 K)} :=
    Ideal.mem_inf.mpr ⟨g.mul_mem_left 2 hx, Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self 2)⟩
  rw [he] at h2x
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp (hf4 h2x)
  have hx2 : x = c * 2 := by
    have h0 : (2 : 𝓞 K) * (x - c * 2) = 0 := by linear_combination -hc
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h two_ne_zero
    · linear_combination h
  rw [← he]
  exact Ideal.mem_inf.mpr ⟨hx, mem_span_singleton'.mpr ⟨c, hx2.symm⟩⟩

variable {N : ℕ} [NeZero N] {f : Ideal (𝓞 K)}

/-- The twisting character is trivial on the rational integers prime to `N`, `2 ∣ N`. -/
theorem twist_int (h2N : 2 ∣ N) (hfP : f ≤ span {(2 : 𝓞 K)}) (h : absNorm f ∣ N)
    (lam : (𝓞 K ⧸ span {(2 : 𝓞 K)})ˣ →* ℂˣ) (v : (ZMod N)ˣ) :
    lam (reduce hfP (integers h v)) = 1 := by
  have hv : reduce hfP (integers h v) = 1 := by
    let n : ℤ := ((v : ZMod N).val : ℤ)
    have hn : (n : ZMod N) = v.val := by simp [n]
    refine (reduce_eq_one_iff hfP _ (n : 𝓞 K) (integers_apply h v n hn).symm).mpr ?_
    have hcop : Nat.Coprime (v : ZMod N).val 2 :=
      Nat.Coprime.coprime_dvd_right h2N (ZMod.val_coe_unit_coprime v)
    obtain ⟨m, hm⟩ : Odd (v : ZMod N).val := by
      rw [Nat.odd_iff]
      have := Nat.Coprime.gcd_eq_one hcop
      rcases Nat.mod_two_eq_zero_or_one (v : ZMod N).val with h0 | h0
      · exfalso
        have h2 : 2 ∣ Nat.gcd (v : ZMod N).val 2 :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 2)
        rw [this] at h2
        omega
      · exact h0
    rw [mem_span_singleton']
    refine ⟨(m : 𝓞 K), ?_⟩
    simp only [n, hm]
    push_cast
    ring
  rw [hv, map_one]

theorem pow_inj3 {w : ℂˣ} (h1 : w ≠ 1) (h3 : w ^ 3 = 1) (k k' : Fin 3)
    (h : w ^ (k : ℕ) = w ^ (k' : ℕ)) : k = k' := by
  have h2 : w ^ 2 ≠ 1 := by
    intro e
    apply h1
    have : w ^ 3 = w ^ 2 * w := pow_succ w 2
    rw [h3, e, one_mul] at this
    exact this.symm
  have h21 : w ^ 2 ≠ w := by
    intro e
    apply h1
    have : w * w = w * 1 := by rw [← pow_two, e, mul_one]
    exact mul_left_cancel this
  have e0 : ∀ m : ℕ, m < 3 → (m = 0 ∨ m = 1 ∨ m = 2) := by omega
  have hkk : (k : ℕ) = k' := by
    rcases e0 k k.isLt with hk | hk | hk <;> rcases e0 k' k'.isLt with hk' | hk' | hk' <;>
      rw [hk, hk'] at h ⊢ <;> simp only [pow_zero, pow_one] at h <;>
      first | rfl | exact absurd h.symm h1 | exact absurd h h1 | exact absurd h.symm h2 |
        exact absurd h h2 | exact absurd h.symm h21 | exact absurd h h21
  exact Fin.ext hkk

/-- **Thirds at discriminant −3.** If `2 ∣ N` and `𝔣 ⊆ (4)`, at most a third of the allowed finite
parts satisfy the unit condition. -/
theorem thrice {D : ℕ} (σ : K →+* ℂ) (hK : Module.finrank ℚ K = 2) (hd : discr K = -((3 : ℕ) : ℤ))
    (h2N : 2 ∣ N) (hf0 : f ≠ ⊥) (hf4 : f ≤ span {(4 : 𝓞 K)}) (h : absNorm f ∣ N)
    (χ : (ZMod N)ˣ →* ℂˣ) :
    3 * Nat.card {ρ : Allowed h D χ // Compatible σ ρ.val} ≤ Nat.card (Allowed h D χ) := by
  classical
  have := finite_allowed (D := D) hf0 h χ
  obtain ⟨z, hz⟩ := exists_zeta hK hd
  have hfP : f ≤ span {(2 : 𝓞 K)} :=
    hf4.trans (span_singleton_le_span_singleton.mpr ⟨2, by norm_num⟩)
  have hP0 : span {(2 : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, span_singleton_eq_bot]; exact two_ne_zero
  have := Ring.HasFiniteQuotients.finiteQuotient hP0
  have hne : red (span {(2 : 𝓞 K)}) (zetaUnit hz) ≠ 1 := by
    intro he
    apply zeta_sub_one_not_mem hz
    have h1 := congrArg Units.val he
    change Ideal.Quotient.mk _ z = (1 : (𝓞 K ⧸ span {(2 : 𝓞 K)})ˣ).val at h1
    rw [Units.val_one, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at h1
    exact h1
  obtain ⟨lam, hlam⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (𝓞 K ⧸ span {(2 : 𝓞 K)})ˣ ℂ hne
  set w := lam (red (span {(2 : 𝓞 K)}) (zetaUnit hz)) with hw
  have hw3 : w ^ 3 = 1 := by
    rw [hw, ← map_pow, ← map_pow, zetaUnit_cube, map_one, map_one]
  let L : FinPart f := lam.comp (reduce hfP)
  have hLu : L (red f (zetaUnit hz)) = w := by
    change lam (reduce hfP (red f (zetaUnit hz))) = w
    rw [hw]
    congr 1
  have hLint : ∀ v, L (integers h v) = 1 := twist_int h2N hfP h lam
  let X := {ρ : Allowed h D χ // Compatible σ ρ.val}
  let j : Fin 3 × X → Allowed h D χ := fun x =>
    ⟨x.2.val.val * L ^ (x.1 : ℕ), exact_twist hf4 hfP lam x.2.val.property.1 x.1, by
      apply MonoidHom.ext
      intro v
      have hv := DFunLike.congr_fun x.2.val.property.2 v
      rw [MonoidHom.comp_apply] at hv
      rw [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, hLint v, one_pow,
        mul_one, hv]⟩
  have hj : Function.Injective j := by
    rintro ⟨k, ρ⟩ ⟨k', ρ'⟩ he
    have hv := congrArg (fun x : Allowed h D χ => x.val (red f (zetaUnit hz))) he
    simp only [j, MonoidHom.mul_apply, MonoidHom.pow_apply, hLu, ρ.property (zetaUnit hz),
      ρ'.property (zetaUnit hz)] at hv
    have hk : k = k' := pow_inj3 hlam hw3 k k' (mul_left_cancel hv)
    subst hk
    have hval := congrArg Subtype.val he
    simp only [j] at hval
    exact Prod.ext rfl (Subtype.ext (Subtype.ext (mul_right_cancel hval)))
  have hc := Nat.card_le_card_of_injective j hj
  rw [Nat.card_prod, show Nat.card (Fin 3) = 3 by simp] at hc
  exact hc

/-- **No compatible finite part when `ζ₃ ≡ 1 (mod 𝔣)`.** -/
theorem zero_of_mem {D : ℕ} (σ : K →+* ℂ) {z : 𝓞 K} (hz : z ^ 2 + z + 1 = 0) (hmem : z - 1 ∈ f)
    (h : absNorm f ∣ N) (χ : (ZMod N)ˣ →* ℂˣ) :
    Nat.card {ρ : Allowed h D χ // Compatible σ ρ.val} = 0 := by
  rw [Nat.card_eq_zero]
  left
  constructor
  intro ρ
  have hc := ρ.property (zetaUnit hz)
  have h1 : red f (zetaUnit hz) = 1 := by
    apply Units.ext
    change Ideal.Quotient.mk f z = 1
    rw [← map_one (Ideal.Quotient.mk f), Ideal.Quotient.eq]
    exact hmem
  rw [h1, map_one] at hc
  exact arch_ne_one σ hz hc.symm

/-- **Halves for a real character** (inversion; any `K` with a unit `u`, `σ(u) ≠ σ(u)⁻¹`). -/
theorem twice_real {D : ℕ} (σ : K →+* ℂ) (u : (𝓞 K)ˣ) (hu : arch σ u ≠ (arch σ u)⁻¹)
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hdN : D ∣ N) (hf0 : f ≠ ⊥) (h : absNorm f ∣ N)
    (χ : (ZMod N)ˣ →* ℂˣ) (hχ : χ⁻¹ = χ) :
    2 * Nat.card {ρ : Allowed h D χ // Compatible σ ρ.val} ≤ Nat.card (Allowed h D χ) := by
  have := finite_allowed (D := D) hf0 h χ
  have hinv : ∀ ρ : Allowed h D χ, Exact ρ.val⁻¹ ∧ (ρ.val⁻¹).comp (integers h) =
      (epsChar N D).toUnitHom / χ := by
    intro ρ
    refine ⟨(exact_inv _).mpr ρ.property.1, ?_⟩
    change (ρ.val.comp (integers h))⁻¹ = _
    rw [ρ.property.2, inverse_target hD hdN, target]
    apply MonoidHom.ext
    intro v
    have hv : χ v = (χ v)⁻¹ := by
      have := congrArg (fun φ => φ v) hχ
      simpa using this.symm
    apply Units.ext
    simp only [MulChar.coe_toUnitHom, MulChar.mul_apply, MulChar.ofUnitHom_coe,
      MonoidHom.div_apply, Units.val_div_eq_div_val]
    rw [hv]
    simp [div_eq_mul_inv, mul_comm]
    left
    rw [← Units.val_inv_eq_inv_val, ← hv]
  let X := {ρ : Allowed h D χ // Compatible σ ρ.val}
  let j : Bool × X → Allowed h D χ := fun ⟨b, ρ⟩ =>
    if b then ρ.val else ⟨ρ.val.val⁻¹, hinv ρ.val⟩
  have hj : Function.Injective j := by
    rintro ⟨b, ρ⟩ ⟨c, η⟩ he
    have hval := congrArg Subtype.val he
    have hv := DFunLike.congr_fun hval (red f u)
    cases b <;> cases c <;> simp only [j, Bool.false_eq_true, ↓reduceIte,
      MonoidHom.inv_apply, ρ.property u, η.property u] at hval hv
    · exact Prod.ext rfl (Subtype.ext (Subtype.ext (inv_injective hval)))
    · exact (hu hv.symm).elim
    · exact (hu hv).elim
    · exact Prod.ext rfl (Subtype.ext (Subtype.ext hval))
  simpa only [Nat.card_prod, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card]; rfl] using
    Nat.card_le_card_of_injective j hj

#print axioms thrice
#print axioms zero_of_mem
#print axioms twice_real

end

end Paper60.SFCM
