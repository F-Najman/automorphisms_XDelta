import Paper60.OpusFour.Separation

/-! # Separation with three involutions (Worker 1, for level 48 at the prime 11)

`G`, `H`, `ε`, `E` are commuting endomorphisms of a vector space over a field of characteristic
zero with `ε² = E² = 1` and the twisted Eichler–Shimura relation `G² − H G + 11 E = 0`. The target
involution `ε` (= ⟨5⟩) is different from the twist `E` (= ⟨11⟩ = ⟨13⟩ on S₂(Γ_Δ(48))). Hecke data:
* `H (1 − ε) = 0`                     (T₁₁ = 0 on ⟨5⟩ = −1),
* `(H² − 16)(1 + E)(1 + ε) = 0`       (T₁₁ = ±4 on the trivial-character piece),
* `(H² + 8)(1 − E)(1 + ε) = 0`        (T₁₁² = −8 on the piece of conductor 24).
With `W = G²`: on `ε = −1`, `W² = 121`; on `ε = 1`, `quadW 11 4 · quadW 11 6 = (W² + 6W + 121)(W² − 14W + 121)`
vanishes at `W`. By `Separation.isCoprime_prod_quad_pow` (11 ∤ 16, 11 ∤ 36, `s = 1`) the polynomial
`W^{2k} − 121^k` separates the two eigenspaces, so every endomorphism commuting with `G^k` commutes
with `ε` (`commute_of_three_involutions`). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82.Sep48

open Polynomial Paper60.OpusFour.Separation Paper60.Row48Hecke.Normality

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The bicommutant of four endomorphisms. -/
abbrev comm4 (a b c d : Module.End K V) : Subalgebra K (Module.End K V) :=
  Subalgebra.centralizer K (Subalgebra.centralizer K ({a, b, c, d} : Set (Module.End K V)) :
    Set (Module.End K V))

omit [CharZero K] in
theorem mem_comm4 {a b c d x : Module.End K V} (hx : x ∈ ({a, b, c, d} : Set _)) :
    x ∈ comm4 a b c d := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  exact ((Subalgebra.mem_centralizer_iff K).mp hg x hx).symm

omit [CharZero K] in
theorem comm4_comm {a b c d : Module.End K V}
    (hpair : ∀ x ∈ ({a, b, c, d} : Set (Module.End K V)), ∀ y ∈ ({a, b, c, d} : Set _),
      x * y = y * x)
    {x y : Module.End K V} (hx : x ∈ comm4 a b c d) (hy : y ∈ comm4 a b c d) :
    x * y = y * x := by
  have hy' : y ∈ Subalgebra.centralizer K ({a, b, c, d} : Set (Module.End K V)) := by
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    refine (Subalgebra.mem_centralizer_iff K).mp hy g ?_
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
    intro z hz
    exact hpair z hz g hg
  exact ((Subalgebra.mem_centralizer_iff K).mp hx y hy').symm

/-- The commutative ring structure on `comm4`. -/
@[instance_reducible]
def comm4Ring {a b c d : Module.End K V}
    (hpair : ∀ x ∈ ({a, b, c, d} : Set (Module.End K V)), ∀ y ∈ ({a, b, c, d} : Set _),
      x * y = y * x) : CommRing (comm4 a b c d) :=
  { (comm4 a b c d).toRing with
    mul_comm := fun x y ↦ Subtype.ext (comm4_comm hpair x.2 y.2) }

omit [CharZero K] in
theorem pow_apply_of_eq_smul (f : Module.End K V) (a : K) (x : V) (h : f x = a • x) (n : ℕ) :
    (f ^ n) x = a ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, pow_succ, mul_comm]

/-- **Separation with three involutions at 11.** -/
theorem commute_of_three_involutions (G H ε E u : Module.End K V)
    (hGH : Commute G H) (hGε : Commute G ε) (hGE : Commute G E) (hHε : Commute H ε)
    (hHE : Commute H E) (hεE : Commute ε E)
    (hq : G ^ 2 - H * G + 11 * E = 0) (hε : ε ^ 2 = 1) (hE : E ^ 2 = 1)
    (hmin : H * (1 - ε) = 0)
    (hp1 : (H ^ 2 - 16) * (1 + E) * (1 + ε) = 0)
    (hp2 : (H ^ 2 + 8) * (1 - E) * (1 + ε) = 0)
    {k : ℕ} (hk : 0 < k) (hu : Commute u (G ^ k)) : Commute u ε := by
  have hpair : ∀ x ∈ ({G, H, E, ε} : Set (Module.End K V)), ∀ y ∈ ({G, H, E, ε} : Set _),
      x * y = y * x := by
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | exact hGH.eq | exact hGH.eq.symm | exact hGE.eq | exact hGE.eq.symm
      | exact hGε.eq | exact hGε.eq.symm | exact hHE.eq | exact hHE.eq.symm
      | exact hHε.eq | exact hHε.eq.symm | exact hεE.eq | exact hεE.eq.symm
  let _ : CommRing (comm4 G H E ε) := comm4Ring hpair
  let g : comm4 G H E ε := ⟨G, mem_comm4 (by simp)⟩
  let h : comm4 G H E ε := ⟨H, mem_comm4 (by simp)⟩
  let e : comm4 G H E ε := ⟨E, mem_comm4 (by simp)⟩
  let f : comm4 G H E ε := ⟨ε, mem_comm4 (by simp)⟩
  have Hq : g ^ 2 - h * g + 11 * e = 0 := Subtype.ext hq
  have Hε : f ^ 2 = 1 := Subtype.ext hε
  have HE : e ^ 2 = 1 := Subtype.ext hE
  have Hmin : h * (1 - f) = 0 := Subtype.ext hmin
  have Hp1 : (h ^ 2 - 16) * (1 + e) * (1 + f) = 0 := Subtype.ext hp1
  have Hp2 : (h ^ 2 + 8) * (1 - e) * (1 + f) = 0 := Subtype.ext hp2
  -- minus side: W² = 121
  have Rminus : (g ^ 4 - 121) * (1 - f) * 2 = 0 := by
    linear_combination (g ^ 2 * (1 - f) - 11 * e * (1 - f)) * (1 - f) * Hq +
      (g ^ 2 * (1 - f) - 11 * e * (1 - f)) * g * Hmin + 121 * (1 - f) ^ 2 * HE -
      (g ^ 4 - 121) * Hε
  -- plus side: quadW 11 4 · quadW 11 6 at W
  set Q4 : comm4 G H E ε := g ^ 4 + 6 * g ^ 2 + 121
  set Q6 : comm4 G H E ε := g ^ 4 - 14 * g ^ 2 + 121
  have Rplus : Q4 * Q6 * (1 + f) * 2 = 0 := by
    linear_combination (Q6 * g ^ 2) * Hp1 + (Q6 * (g ^ 2 + h * g + 11) * (1 + e) * (1 + f)) * Hq -
      11 * Q6 * (g ^ 2 + h * g + 11) * (1 + f) * HE + (Q4 * g ^ 2) * Hp2 +
      (Q4 * (g ^ 2 + h * g - 11) * (1 - e) * (1 + f)) * Hq +
      11 * Q4 * (g ^ 2 + h * g - 11) * (1 + f) * HE
  have two_unit : ∀ z : comm4 G H E ε, z * 2 = 0 → z = 0 := by
    intro z hz
    have h2 : (2 : comm4 G H E ε) * algebraMap K _ (2⁻¹ : K) = 1 := by
      rw [← map_ofNat (algebraMap K (comm4 G H E ε)) 2, ← map_mul,
        mul_inv_cancel₀ two_ne_zero, map_one]
    calc z = z * 2 * algebraMap K _ (2⁻¹ : K) := by rw [mul_assoc, h2, mul_one]
      _ = 0 := by rw [hz, zero_mul]
  have Em : (G ^ 4 - 121) * (1 - ε) = 0 := congrArg Subtype.val (two_unit _ Rminus)
  have Ep : (G ^ 4 + 6 * G ^ 2 + 121) * (G ^ 4 - 14 * G ^ 2 + 121) * (1 + ε) = 0 :=
    congrArg Subtype.val (two_unit _ Rplus)
  have cancel2 : ∀ y : V, y + y = 0 → y = 0 := fun y hy => by
    have : (2 : K) • y = 0 := by rw [two_smul]; exact hy
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  set W : Module.End K V := G ^ 2 with hWdef
  have hWε : Commute W ε := hGε.pow_left 2
  -- the two eigenspace statements
  have hminusW : ∀ x, ε x = -x → (G ^ 4) x = (121 : K) • x := by
    intro x hx
    have e1 := LinearMap.congr_fun Em x
    rw [mul_apply_eq_comp, LinearMap.zero_apply] at e1
    have hx2 : (1 - ε) x = x + x := by
      rw [LinearMap.sub_apply, hx, one_apply_eq_self, sub_neg_eq_add]
    rw [hx2, map_add] at e1
    have e2 := cancel2 _ e1
    rw [LinearMap.sub_apply, sub_eq_zero] at e2
    rw [e2, Module.End.ofNat_apply, ← Nat.cast_smul_eq_nsmul K]
    norm_num
  obtain ⟨α, β, hab⟩ := isCoprime_prod_quad_pow K 11 (by norm_num) [4, 6]
    (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> decide) 1 (Or.inl rfl) (Nat.mul_pos two_pos hk)
  have hA : aeval W (([4, 6] : List ℤ).map (quadW K 11)).prod =
      ((Q4 * Q6 : comm4 G H E ε) : Module.End K V) := by
    rw [hWdef, show G ^ 2 = ((g ^ 2 : comm4 G H E ε) : Module.End K V) from rfl,
      ← Polynomial.aeval_subalgebra_coe]
    congr 1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, quadW,
      map_mul, map_sub, map_add, map_pow, aeval_X, map_intCast, map_natCast, Q4, Q6]
    push_cast
    ring
  have hplusW : ∀ x, ε x = x → aeval W (([4, 6] : List ℤ).map (quadW K 11)).prod x = 0 := by
    intro x hx
    have e1 := LinearMap.congr_fun Ep x
    rw [mul_apply_eq_comp, LinearMap.zero_apply] at e1
    have hx2 : (1 + ε) x = x + x := by
      rw [LinearMap.add_apply, hx, one_apply_eq_self]
    rw [hx2, map_add] at e1
    rw [hA]
    exact cancel2 _ e1
  set c : K := (-(((11 : ℕ) : K) * ((1 : ℤ) : K))) ^ (2 * k) with hc
  let P : Module.End K V := aeval W (X ^ (2 * k) - C c)
  have hPε : Commute P ε := (commute_aeval hWε.symm _).symm
  refine commute_of_separating ε u P (aeval W β) two_ne_zero hε hPε
    (commute_aeval_aeval W β _) ?_ ?_ ?_
  · intro x hx
    change aeval W (X ^ (2 * k) - C c) x = 0
    have hc' : c = (121 : K) ^ k := by rw [hc, pow_mul]; norm_num
    rw [map_sub, aeval_X_pow, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply, hc',
      hWdef, ← pow_mul, show 2 * (2 * k) = 4 * k by ring, pow_mul,
      pow_apply_of_eq_smul _ _ x (hminusW x hx), sub_self]
  · intro x hx
    have e := LinearMap.congr_fun (congrArg (aeval W) hab) x
    rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      mul_apply_eq_comp, hplusW x hx, map_zero, zero_add, one_apply_eq_self] at e
    exact e
  · have hP : P = aeval (W ^ (2 * k)) (X - C c) := by
      simp [P, map_sub, aeval_X_pow, aeval_X]
    rw [hP]
    apply commute_aeval
    rw [hWdef, ← pow_mul, show 2 * (2 * k) = k * 4 by ring, pow_mul]
    exact hu.pow_right 4

end Paper60.Lemma82.Sep48

#print axioms Paper60.Lemma82.Sep48.commute_of_three_involutions
