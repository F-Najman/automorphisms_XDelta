import Paper60.CharacterHeckeWork.Hecke720.Multiplicity

/-! # Reusable: summing several eigenvalue contributions to `Re tr(Tₚ² | S₂(Γ₀(N)))`

`Hecke720.trace_sq_ge_of_eigen` handles one eigenvalue. Here eigenspaces of `Tₚ` (`p ∤ N`) for
**distinct** eigenvalues are combined: they are independent (`Module.End.eigenspaces_iSupIndep`),
so `tr(Tₚ² | ⨆ₐ W_a) = Σₐ a² dim W_a` (`LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup`), and the
Petersson complement of `⨆ₐ W_a` contributes `≥ 0` (`HeckeInclusion.trace_restrict_le`).

This is the "sum of sources" lemma that the source-36 handoffs list as missing for 540 and 900. -/

namespace Paper60.CharacterHeckeWork.Hecke1440

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720

noncomputable section

variable {N : ℕ} [NeZero N]

theorem eigenW_eq_eigenspace {p : ℕ} [NeZero p] (a : ℂ) :
    eigenW N p a = (heckeGamma0 N p).eigenspace a := by
  ext f
  rw [mem_eigenW, Module.End.mem_eigenspace_iff]

/-- **Multi-eigenvalue trace bound.** For a prime-to-`N` index `p` and any finite set `s` of real
numbers, `Σ_{a ∈ s} a² · dim(a-eigenspace of Tₚ on S₂(Γ₀(N))) ≤ Re tr(Tₚ² | S₂(Γ₀(N)))`, and the
trace is real. -/
theorem trace_sq_ge_sum_eigen {p : ℕ} [NeZero p] (hpN : p.Coprime N) (s : Finset ℝ) :
    (∑ a ∈ s, a ^ 2 * (Module.finrank ℂ (eigenW N p (a : ℂ)) : ℝ)) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).im = 0 := by
  have : (Gamma0 N).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_Gamma0 N)
  have : FiniteDimensional ℂ (SH (Gamma0 N)) := finiteDimensional_SH
  let T := heckeGamma0 N p
  let Nf : ℝ → Submodule ℂ (SH (Gamma0 N)) := fun a ↦ eigenW N p (a : ℂ)
  let W : Submodule ℂ (SH (Gamma0 N)) := ⨆ a ∈ s, Nf a
  have hNT : ∀ a, Set.MapsTo T (Nf a) (Nf a) := fun a w hw ↦ eigenW_stable w hw
  have hWT : ∀ w ∈ W, T w ∈ W := LinearMap.mapsTo_biSup_of_mapsTo (s : Set ℝ) hNT
  obtain ⟨hle, him⟩ := trace_restrict_le (peterssonCoreH (Gamma1_le_Gamma0 N)) T T
    (heckeGamma0_adj hpN) W hWT hWT
  have hind : iSupIndep (fun a : s ↦ Nf a) := by
    have h := (Module.End.eigenspaces_iSupIndep T).comp
      (f := fun a : s ↦ ((a : ℝ) : ℂ))
      (fun x y hxy ↦ Subtype.ext (Complex.ofReal_injective hxy))
    convert h using 2 with a
    exact eigenW_eq_eigenspace _
  have hNT2 : ∀ a, Set.MapsTo (T * T) (Nf a) (Nf a) := fun a w hw ↦ hNT a (hNT a hw)
  have hsplit := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup s hind hNT2 W rfl
    (fun w hw ↦ hWT _ (hWT w hw))
  have hterm : ∀ a ∈ s, LinearMap.trace ℂ (Nf a) ((T * T).restrict (hNT2 a)) =
      ((a ^ 2 * (Module.finrank ℂ (eigenW N p (a : ℂ)) : ℝ) : ℝ) : ℂ) := fun a _ ↦ by
    have h := restrict_sq_eigenW (N := N) (p := p) (a : ℂ)
    change LinearMap.trace ℂ (eigenW N p (a : ℂ))
      ((heckeGamma0 N p * heckeGamma0 N p).restrict (eigenW_stable_sq (a : ℂ))) = _
    rw [h, map_smul, LinearMap.trace_id, smul_eq_mul]
    push_cast
    ring
  rw [hsplit, Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.ofReal_re] at hle
  rw [sq (heckeGamma0 N p)]
  exact ⟨hle, him⟩

variable {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]

/-- **Two sources with distinct eigenvalues.** If `f₁ ∈ S₂(Γ₀(M₁))`, `f₂ ∈ S₂(Γ₀(M₂))` are nonzero
`Tₚ`-eigenforms with real eigenvalues `a₁ ≠ a₂`, `M₁, M₂ ∣ N`, `p ∤ N` prime, then
`a₁² τ(N/M₁) + a₂² τ(N/M₂) ≤ Re tr(Tₚ² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem trace_sq_ge_of_two_eigen (h₁ : M₁ ∣ N) (h₂ : M₂ ∣ N) {p : ℕ} [NeZero p] (hp : p.Prime)
    (hpN : p.Coprime N) {f₁ : SH (Gamma0 M₁)} {f₂ : SH (Gamma0 M₂)} (hf₁ : f₁ ≠ 0)
    (hf₂ : f₂ ≠ 0) {a₁ a₂ : ℝ} (hT₁ : heckeGamma0 M₁ p f₁ = (a₁ : ℂ) • f₁)
    (hT₂ : heckeGamma0 M₂ p f₂ = (a₂ : ℂ) • f₂) (hne : a₁ ≠ a₂) :
    a₁ ^ 2 * ((N / M₁).divisors.card : ℝ) + a₂ ^ 2 * ((N / M₂).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).im = 0 := by
  obtain ⟨hle, him⟩ := trace_sq_ge_sum_eigen (N := N) hpN {a₁, a₂}
  rw [Finset.sum_pair hne] at hle
  have c₁ : ((N / M₁).divisors.card : ℝ) ≤ Module.finrank ℂ (eigenW N p (a₁ : ℂ)) := by
    exact_mod_cast card_le_finrank_eigen h₁ hp hpN hf₁ hT₁
  have c₂ : ((N / M₂).divisors.card : ℝ) ≤ Module.finrank ℂ (eigenW N p (a₂ : ℂ)) := by
    exact_mod_cast card_le_finrank_eigen h₂ hp hpN hf₂ hT₂
  refine ⟨le_trans ?_ hle, him⟩
  exact add_le_add (mul_le_mul_of_nonneg_left c₁ (sq_nonneg _))
    (mul_le_mul_of_nonneg_left c₂ (sq_nonneg _))

end

end Paper60.CharacterHeckeWork.Hecke1440
