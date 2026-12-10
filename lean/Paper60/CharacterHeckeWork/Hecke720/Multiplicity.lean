import Paper60.IndependentWork.HeckeInclusion.Result

/-! # Stage Hecke720: reusable degeneracy multiplicity bound for `Re tr(Tₚ² | S₂(Γ₀(N)))`

For `M ∣ N`, a prime `p ∤ N`, and a nonzero `f ∈ S₂(Γ₀(M))` with `Tₚ f = a f` (`a` real):

* `V d h : S₂(Γ₀(M)) → S₂(Γ₀(N))`, `f ↦ f(dτ)` for `d M ∣ N` (Tau Ceti's `levelRaiseₗ`);
  `hecke_V`: it commutes with `Tₚ` (`heckeTCuspNat_levelRaise`).
* `linearIndependent_V`: the images `V_d f`, `d ∣ N/M`, are linearly independent
  (Tau Ceti's `CuspForm.linearIndependent_levelRaise`: their `q`-expansions are `expand d` of a
  nonzero series, so they have strictly ordered leading exponents).
* `card_le_finrank_eigen`: the `a`-eigenspace of `Tₚ` on `S₂(Γ₀(N))` has dimension `≥ τ(N/M)`.
* `trace_sq_ge_of_eigen`: `a² · τ(N/M) ≤ Re tr(Tₚ² | S₂(Γ₀(N)))`, and the trace is real.
  The complement contributes `≥ 0` by Petersson positivity (`HeckeInclusion.trace_restrict_le`,
  `Tₚ` self-adjoint on `Γ₀` since the diamonds are trivial). -/

namespace Paper60.CharacterHeckeWork.Hecke720

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

/-- The diamond operators are trivial on `S₂(Γ₀(N))`. -/
theorem diamondH_gamma0' {N : ℕ} [NeZero N] (d : (ZMod N)ˣ) (f : SH (Gamma0 N)) :
    diamondH (Gamma1_le_Gamma0 N) le_rfl d f = f := by
  apply resH_injective (Gamma1_le_Gamma0 N)
  rw [resH_diamondH]
  obtain ⟨b, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  exact (mem_range_resH_iff (Gamma1_le_Gamma0 N) le_rfl _).mp ⟨f, rfl⟩ b b.2

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- The degeneracy operator `V_d : f ↦ f(dτ)`, `S₂(Γ₀(M)) → S₂(Γ₀(N))`, for `d M ∣ N`. -/
def V (d : ℕ) [NeZero d] (h : d * M ∣ N) : SH (Gamma0 M) →ₗ[ℂ] SH (Gamma0 N) :=
  TauCeti.CuspForm.levelRaiseₗ d (Gamma0_map_le_conjAct_scaleGL_of_dvd h)

omit [NeZero M] [NeZero N] in
theorem V_apply (d : ℕ) [NeZero d] (h : d * M ∣ N) (f : SH (Gamma0 M)) (τ : ℍ) :
    V d h f τ = f (scaleGL d • τ) := by
  simp [V]

/-- **`V_d` commutes with `Tₚ`** for every prime `p ∤ N`. -/
theorem hecke_V (d : ℕ) [NeZero d] (h : d * M ∣ N) {p : ℕ} [NeZero p] (hp : p.Prime)
    (hpN : p.Coprime N) (f : SH (Gamma0 M)) :
    heckeGamma0 N p (V d h f) = V d h (heckeGamma0 M p f) := by
  apply resH_injective (Gamma1_le_Gamma0 N)
  rw [resH_heckeH]
  have hV : ∀ g : SH (Gamma0 M), TauCeti.CuspForm.levelRaise d
      (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
      (resH (Gamma1_le_Gamma0 M) g) = resH (Gamma1_le_Gamma0 N) (V d h g) := fun g ↦
    _root_.CuspForm.ext fun τ ↦ by
      rw [TauCeti.CuspForm.levelRaise_apply, coe_resH, coe_resH, V_apply]
  have key := heckeTCuspNat_levelRaise 2 h hp hpN (resH (Gamma1_le_Gamma0 M) f)
  rw [hV, ← resH_heckeH (Gamma1_le_Gamma0 M) le_rfl p f, hV] at key
  exact key

/-- The `a`-eigenspace of `Tₚ` on `S₂(Γ₀(N))`. -/
def eigenW (N : ℕ) [NeZero N] (p : ℕ) [NeZero p] (a : ℂ) : Submodule ℂ (SH (Gamma0 N)) :=
  LinearMap.ker (heckeGamma0 N p - a • LinearMap.id)

theorem mem_eigenW {p : ℕ} [NeZero p] {a : ℂ} {f : SH (Gamma0 N)} :
    f ∈ eigenW N p a ↔ heckeGamma0 N p f = a • f := by
  simp [eigenW, sub_eq_zero]

theorem eigenW_stable {p : ℕ} [NeZero p] {a : ℂ} :
    ∀ w ∈ eigenW N p a, heckeGamma0 N p w ∈ eigenW N p a := by
  intro w hw
  rw [mem_eigenW] at hw ⊢
  rw [hw, map_smul, hw]

omit [NeZero M] [NeZero N] in
theorem dvd_of_mem_divisors_div (hMN : M ∣ N) (d : (N / M).divisors) : (d : ℕ) * M ∣ N := by
  rw [mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd hMN).mp (Nat.dvd_of_mem_divisors d.property)

instance (d : (N / M).divisors) : NeZero (d : ℕ) := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩

omit [NeZero M] [NeZero N] in
/-- **Distinct degeneracy images are independent.** For `f ≠ 0`, the `V_d f`, `d ∣ N/M`, are
linearly independent in `S₂(Γ₀(N))`. -/
theorem linearIndependent_V (hMN : M ∣ N) {f : SH (Gamma0 M)} (hf : f ≠ 0) :
    LinearIndependent ℂ
      (fun d : (N / M).divisors ↦ V (d : ℕ) (dvd_of_mem_divisors_div hMN d) f) :=
  _root_.CuspForm.linearIndependent_levelRaise (TauCeti.one_mem_strictPeriods_Gamma0_map M)
    (d := fun d : (N / M).divisors ↦ (d : ℕ)) Subtype.val_injective
    (fun d ↦ Gamma0_map_le_conjAct_scaleGL_of_dvd (dvd_of_mem_divisors_div hMN d)) hf

/-- **Degeneracy multiplicity bound.** If `f ∈ S₂(Γ₀(M))` is nonzero with `Tₚ f = a f`, then the
`a`-eigenspace of `Tₚ` on `S₂(Γ₀(N))` has dimension at least `τ(N/M)`. -/
theorem card_le_finrank_eigen (hMN : M ∣ N) {p : ℕ} [NeZero p] (hp : p.Prime)
    (hpN : p.Coprime N) {f : SH (Gamma0 M)} (hf : f ≠ 0) {a : ℂ}
    (hTf : heckeGamma0 M p f = a • f) :
    (N / M).divisors.card ≤ Module.finrank ℂ (eigenW N p a) := by
  have hmem : ∀ d : (N / M).divisors,
      V (d : ℕ) (dvd_of_mem_divisors_div hMN d) f ∈ eigenW N p a := fun d ↦ by
    rw [mem_eigenW, hecke_V _ _ hp hpN, hTf, map_smul]
  let w : (N / M).divisors → eigenW N p a := fun d ↦ ⟨_, hmem d⟩
  have hw : LinearIndependent ℂ w :=
    LinearIndependent.of_comp (v := w) (eigenW N p a).subtype (linearIndependent_V hMN hf)
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  simpa using hw.fintype_card_le_finrank

/-- `Tₚ` is Petersson-self-adjoint on `S₂(Γ₀(N))`, `p ∤ N`. -/
theorem heckeGamma0_adj {p : ℕ} [NeZero p] (hpN : p.Coprime N) (x y : SH (Gamma0 N)) :
    (peterssonCoreH (Gamma1_le_Gamma0 N)).inner (heckeGamma0 N p x) y =
      (peterssonCoreH (Gamma1_le_Gamma0 N)).inner x (heckeGamma0 N p y) := by
  have h := peterssonCoreH_adj (Gamma1_le_Gamma0 N) le_rfl hpN x y
  rw [mul_apply_eq_comp, diamondH_gamma0'] at h
  exact h

/-- `Tₚ² = a² ` on the `a`-eigenspace. -/
theorem eigenW_stable_sq {p : ℕ} [NeZero p] (a : ℂ) :
    ∀ w ∈ eigenW N p a, (heckeGamma0 N p * heckeGamma0 N p) w ∈ eigenW N p a :=
  fun w hw ↦ eigenW_stable (N := N) (p := p) (a := a) _
    (eigenW_stable (N := N) (p := p) (a := a) w hw)

theorem restrict_sq_eigenW {p : ℕ} [NeZero p] (a : ℂ) :
    (heckeGamma0 N p * heckeGamma0 N p).restrict (eigenW_stable_sq a) =
      (a ^ 2) • (LinearMap.id : eigenW N p a →ₗ[ℂ] eigenW N p a) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change heckeGamma0 N p (heckeGamma0 N p (x : SH (Gamma0 N))) = (a ^ 2) • (x : SH (Gamma0 N))
  have hx := mem_eigenW.mp x.2
  rw [hx, map_smul, hx, smul_smul, sq]

/-- **Reusable trace bound from one eigenform and its degeneracy images.** If `M ∣ N`, `p ∤ N`
is prime and `f ∈ S₂(Γ₀(M))` is nonzero with `Tₚ f = a f`, `a ∈ ℝ`, then
`a² · τ(N/M) ≤ Re tr(Tₚ² | S₂(Γ₀(N)))`, and this trace is real. -/
theorem trace_sq_ge_of_eigen (hMN : M ∣ N) {p : ℕ} [NeZero p] (hp : p.Prime)
    (hpN : p.Coprime N) {f : SH (Gamma0 M)} (hf : f ≠ 0) {a : ℝ}
    (hTf : heckeGamma0 M p f = (a : ℂ) • f) :
    a ^ 2 * ((N / M).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).im = 0 := by
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  obtain ⟨hle, him⟩ := trace_restrict_le (peterssonCoreH (Gamma1_le_Gamma0 N))
    (heckeGamma0 N p) (heckeGamma0 N p) (heckeGamma0_adj hpN) (eigenW N p (a : ℂ))
    eigenW_stable eigenW_stable
  rw [restrict_sq_eigenW, map_smul, LinearMap.trace_id, smul_eq_mul] at hle
  have hre : (((a : ℂ) ^ 2) * (Module.finrank ℂ (eigenW N p (a : ℂ)) : ℂ)).re =
      a ^ 2 * (Module.finrank ℂ (eigenW N p (a : ℂ)) : ℝ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at hle
  have hc : ((N / M).divisors.card : ℝ) ≤ Module.finrank ℂ (eigenW N p (a : ℂ)) := by
    exact_mod_cast card_le_finrank_eigen hMN hp hpN hf hTf
  rw [sq (heckeGamma0 N p)]
  refine ⟨le_trans (mul_le_mul_of_nonneg_left hc (sq_nonneg a)) hle, him⟩

end

end Paper60.CharacterHeckeWork.Hecke720
