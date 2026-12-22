import RMTable2SdeltaB
import RMTable2Sdelta
import NormalizerDelta.Gamma1KK
import NormalizerDelta.StarCount

/-! # Table 2: the column `i_Δ s_Δ` at the five remaining rows

Rows `100: 19`, `196: 27`, `200: 9`, `200: 11`, `200: 39` (Lean indices 7, 22, 23, 25, 27). Here
`h(N) = 2` and `h*_Δ = p ∈ {5, 7}` are coprime with `(2p)² ∣ N`. An element of
`Nor(Γ₀(N)) ∩ Nor(Γ_Δ(N))` lies in `D_2⁻¹Γ₀(N/4)⁺D_2 ∩ D_p⁻¹Γ₀(N/p²)⁺D_p` (`normG_le_MStar`), and
the intersection of `D_a⁻¹Γ₀(N/a²)⁺D_a` and `D_b⁻¹Γ₀(N/b²)⁺D_b` for coprime `a, b` consists of
Atkin–Lehner elements of level `N` (`isAtkinLehner_of_inter`, via the Newman form at `ab` and
`isAtkinLehner_of_newmanForm`). Hence `s_Δ = #{Q ∥ N : ι_Q(Δ) = Δ}` as for `4 ∤ N, 9 ∤ N`
(`sDelta_eq_sIota_of_AL`), a finite computation.

Manuscript `main.tex` (fd7834f): Corollary 10.4 (`cor:order`), line 750 (definition of `s_Δ`),
and line 839 (the column `i_Δ s_Δ` of Table 2).
-/

set_option autoImplicit false

namespace Paper60.RMTable2

open Matrix NormalizerLean NormalizerLean.Table2 NormalizerLean.IndexComputation
open Paper60.IndependentWork.GenusEnumeration
open scoped MatrixGroups

section Inter

variable {N : ℕ} [NeZero N]

private theorem entry_products {g : SL(2, ℝ)} {h e : ℕ} {a b c d : ℤ} {ε : ℝ}
    (he : 0 < e) (hh : 0 < h) (hε : ε = 1 ∨ ε = -1)
    (hgm : (g : Matrix (Fin 2) (Fin 2) ℝ) =
      (ε / Real.sqrt e) • !![(a : ℝ) * e, (b : ℝ) / h; (N : ℝ) * c / h, (d : ℝ) * e]) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * h = a * c * N ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * h = b * d := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hs : Real.sqrt e ^ 2 = e := Real.sq_sqrt he'.le
  have hs0 : Real.sqrt e ≠ 0 := (Real.sqrt_pos.2 he').ne'
  have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have k : (ε / Real.sqrt e) * (ε / Real.sqrt e) = 1 / e := by
    rw [div_mul_div_comm, ← pow_two, ← pow_two, hε2, hs]
  have he0 : (e : ℝ) ≠ 0 := he'.ne'
  rw [hgm]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
  constructor
  · calc ε / Real.sqrt e * (a * e) * (ε / Real.sqrt e * (N * c / h)) * h
          = ((ε / Real.sqrt e) * (ε / Real.sqrt e)) * (a * e) * (N * c / h) * h := by ring
      _ = a * c * N := by rw [k]; field_simp
  · calc ε / Real.sqrt e * (b / h) * (ε / Real.sqrt e * (d * e)) * h
          = ((ε / Real.sqrt e) * (ε / Real.sqrt e)) * (b / h) * (d * e) * h := by ring
      _ = b * d := by rw [k]; field_simp

/-- For coprime `a, b` with `(ab)² ∣ N`, an element of `D_a⁻¹Γ₀(N/a²)⁺D_a ∩ D_b⁻¹Γ₀(N/b²)⁺D_b`
is an Atkin–Lehner element of level `N`. -/
theorem isAtkinLehner_of_inter {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hsq : (a * b) ^ 2 ∣ N) {g : SL(2, ℝ)} (hga : g ∈ conjPlus N a) (hgb : g ∈ conjPlus N b) :
    ∃ Q : ℕ, Q ∣ N ∧ IsAtkinLehner N Q g := by
  have hH0 : 0 < a * b := Nat.mul_pos ha hb
  have hsa : a ^ 2 ∣ N := (pow_dvd_pow_of_dvd (dvd_mul_right a b) 2).trans hsq
  have hsb : b ^ 2 ∣ N := (pow_dvd_pow_of_dvd (dvd_mul_left b a) 2).trans hsq
  have hgH : g ∈ conjPlus N (a * b) := conjPlus_mono ha (dvd_mul_right a b) hsq hga
  have hNF := isNewmanFormH_of_mem_conjPlus hH0 hsq hgH
  obtain ⟨A, B, C, D, e, he, hen, hdet, ε, hε, hgm⟩ := hNF
  obtain ⟨A1, B1, C1, D1, e1, he1, -, -, ε1, hε1, hgm1⟩ := isNewmanFormH_of_mem_conjPlus ha hsa hga
  obtain ⟨A2, B2, C2, D2, e2, he2, -, -, ε2, hε2, hgm2⟩ := isNewmanFormH_of_mem_conjPlus hb hsb hgb
  obtain ⟨p1, q1⟩ := entry_products he hH0 hε hgm
  obtain ⟨p2, q2⟩ := entry_products he1 ha hε1 hgm1
  obtain ⟨p3, q3⟩ := entry_products he2 hb hε2 hgm2
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  -- `A C = A₁ C₁ b = A₂ C₂ a` and `B D = B₁ D₁ b = B₂ D₂ a`
  push_cast at p1 q1
  have eAC1 : A * C = A1 * C1 * b := by
    have : (A * C : ℝ) * N = (A1 * C1 * b : ℝ) * N := by linear_combination -p1 + (b : ℝ) * p2
    exact_mod_cast mul_right_cancel₀ hN0 this
  have eAC2 : A * C = A2 * C2 * a := by
    have : (A * C : ℝ) * N = (A2 * C2 * a : ℝ) * N := by linear_combination -p1 + (a : ℝ) * p3
    exact_mod_cast mul_right_cancel₀ hN0 this
  have eBD1 : B * D = B1 * D1 * b := by
    have : (B * D : ℝ) = (B1 * D1 * b : ℝ) := by linear_combination -q1 + (b : ℝ) * q2
    exact_mod_cast this
  have eBD2 : B * D = B2 * D2 * a := by
    have : (B * D : ℝ) = (B2 * D2 * a : ℝ) := by linear_combination -q1 + (a : ℝ) * q3
    exact_mod_cast this
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  have hAC : ((a * b : ℕ) : ℤ) ∣ A * C := by
    push_cast
    exact hcop.mul_dvd ⟨A2 * C2, by rw [eAC2]; ring⟩ ⟨A1 * C1, by rw [eAC1]; ring⟩
  have hBD : ((a * b : ℕ) : ℤ) ∣ B * D := by
    push_cast
    exact hcop.mul_dvd ⟨B2 * D2, by rw [eBD2]; ring⟩ ⟨B1 * D1, by rw [eBD1]; ring⟩
  exact isAtkinLehner_of_newmanForm hH0 hsq (isNewmanFormH_of_mem_conjPlus hH0 hsq hgH) he hen
    hdet hε hgm hAC hBD

end Inter

section Count

variable {N : ℕ} [NeZero N]

/-- `s_Δ = #{Q ∥ N : ι_Q(Δ) = Δ}` whenever every element of `Nor(Γ₀(N)) ∩ Nor(Γ_Δ(N))` is an
Atkin–Lehner element of level `N` (no hypothesis on `4 ∣ N`, `9 ∣ N`). -/
theorem sDelta_eq_sIota_of_AL (Δ : Subgroup (ZMod N)ˣ)
    (hAL : ∀ g ∈ Norm0 N, g ∈ NormG (GammaDeltaR N Δ) → ∃ Q, Q ∣ N ∧ IsAtkinLehner N Q g) :
    sDelta N Δ = sIota N Δ := by
  classical
  let gQ : (Q : ℕ) → Q ∣ N → Nat.Coprime Q (N / Q) → SL(2, ℝ) :=
    fun Q hQ hc => Classical.choose (exists_isAtkinLehner' hQ hc)
  have hgQ : ∀ Q hQ hc, IsAtkinLehner N Q (gQ Q hQ hc) :=
    fun Q hQ hc => Classical.choose_spec (exists_isAtkinLehner' hQ hc)
  let F : {Q : ℕ // Q ∣ N ∧ Nat.Coprime Q (N / Q) ∧ ∀ u, u ∈ Δ ↔ ∃ d ∈ Δ, IsIota N Q d u} →
      {x : B N // ∃ g : SL(2, ℝ), x.IsClassOf g ∧ g ∈ NormG (GammaDeltaR N Δ)} :=
    fun Q => ⟨QuotientGroup.mk ⟨gQ Q.1 Q.2.1 Q.2.2.1,
        isAtkinLehner_mem_normalizer' Q.2.1 (hgQ _ Q.2.1 Q.2.2.1)⟩,
      gQ Q.1 Q.2.1 Q.2.2.1, ⟨_, rfl⟩,
      (al_mem_normG_iff Q.2.1 Q.2.2.1 (hgQ _ Q.2.1 Q.2.2.1) Δ).2 Q.2.2.2⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨Q, hQ, hc, hs⟩ ⟨Q', hQ', hc', hs'⟩ hFF
      have := congrArg Subtype.val hFF
      simp only [F] at this
      rw [B.mk_eq_mk_iff] at this
      have h1 := (isAtkinLehner_one_iff' N _).mpr this
      have h2 := isAtkinLehner_mul (by rw [mul_one]; exact hQ) (hgQ Q hQ hc) h1
      rw [mul_one, mul_inv_cancel_left] at h2
      exact Subtype.ext (isAtkinLehner_unique hQ hQ' h2 (hgQ Q' hQ' hc'))
    · rintro ⟨x, g, ⟨hgB, rfl⟩, hgN⟩
      obtain ⟨Q, hQ, hg⟩ := hAL g hgB hgN
      have hc := coprime_of_isAtkinLehner hQ hg
      refine ⟨⟨Q, hQ, hc, (al_mem_normG_iff hQ hc hg Δ).1 hgN⟩, Subtype.ext ?_⟩
      obtain ⟨-, hcl⟩ := isALClass_mk hQ (hgQ Q hQ hc)
      obtain ⟨hgB', heq⟩ := hcl g hg
      exact heq
  exact (Nat.card_eq_of_bijective F hF).symm

end Count

/-- The five rows with `s_Δ = 4`. -/
def alRows : Finset (Fin 28) := {7, 22, 23, 25, 27}

/-- The finite checks for a row of `alRows`: `h*_Δ` on the mask, `h(N) = 2`, `gcd(2, h*) = 1`,
`(2h*)² ∣ N`, and `i_Δ · #{Q ∥ N : ι_Q(Δ) = Δ}` is the printed column. -/
def alCheck (i : Fin 28) : Bool :=
  let r := entries i
  let N := r.level
  let h := r.h
  (admissibleB N (rowMask r) h &&
    (List.range (N + 1)).all (fun k => !admissibleB N (rowMask r) k || h % k == 0)) &&
  (N % (2 * 2) == 0 &&
    (List.range 25).all (fun d => !(d != 0 && 24 % d == 0 && N % (d * d) == 0) || 2 % d == 0)) &&
  Nat.gcd 2 h == 1 && N % ((2 * h) ^ 2) == 0 && decide (0 < h) &&
  r.diamondIndex * sIotaB N (rowMask r) == isColumn i

set_option maxHeartbeats 0 in
theorem alCheck_rows : ∀ i ∈ alRows, alCheck i = true := by decide +kernel

/-- **The column `i_Δ s_Δ` of Table 2** for the five rows of `alRows`. -/
theorem index_mul_sDelta_al (i : Fin 28) (hi : i ∈ alRows) :
    (entries i).subgroup.index * sDelta (entries i).level (entries i).subgroup = isColumn i := by
  letI : NeZero (entries i).level := ⟨(entries i).level_ne_zero⟩
  have hc := alCheck_rows i hi
  simp only [alCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨hstarc, ⟨hsq, hmax⟩⟩, hgcd⟩, hsq2⟩, hpos⟩, hcol⟩ := hc
  set r := entries i with hr
  have hstar : hStar r.level r.subgroup = r.h := by
    rw [← maskSub_eq i]
    exact hStar_maskSub (mask_valid i) hstarc.1 hstarc.2
  have hpart : hPart r.level = 2 := by
    refine hPart_eq_of_check (by norm_num) hsq fun d hd hd0 h24d hNd => ?_
    rcases hmax d hd with h' | h'
    · exact absurd h' (by simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq,
        beq_eq_false_iff_ne, ne_eq]; omega)
    · exact h'
  have hAL : ∀ g ∈ Norm0 r.level, g ∈ NormG (GammaDeltaR r.level r.subgroup) →
      ∃ Q, Q ∣ r.level ∧ IsAtkinLehner r.level Q g := by
    intro g hg0 hgD
    have h1 : g ∈ conjPlus r.level 2 := by
      have := normG_le_MStar r.level (⊤ : Subgroup (ZMod r.level)ˣ)
      rw [gammaDeltaR_top, MStar_eq, hStar_top, hpart] at this
      exact this hg0
    have h2 : g ∈ conjPlus r.level r.h := by
      have := normG_le_MStar r.level r.subgroup
      rw [MStar_eq, hstar] at this
      exact this hgD
    exact isAtkinLehner_of_inter (by norm_num) hpos hgcd (Nat.dvd_of_mod_eq_zero hsq2) h1 h2
  rw [sDelta_eq_sIota_of_AL _ hAL, ← maskSub_eq i, sIota_eq_sIotaB, maskSub_eq i,
    (NormalizerLean.Table2.indices i).1]
  exact hcol

end Paper60.RMTable2

#print axioms Paper60.RMTable2.isAtkinLehner_of_inter
#print axioms Paper60.RMTable2.sDelta_eq_sIota_of_AL
#print axioms Paper60.RMTable2.index_mul_sDelta_al
