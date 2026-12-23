import CheckOldformDegeneracyIndependencePrime
import CheckOldformDegeneracyIndependenceComposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open ModularCurve
open scoped TensorProduct

noncomputable section

local notation "I[" r "]" => {d : ℕ // d ∈ Nat.divisors r}

private def primeDivisorEmbedding {q r : ℕ} (hq : q.Prime) (hr : r ≠ 0) :
    I[r] ⊕ I[r] → I[q * r]
  | .inl d => ⟨d.val, Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors d.property).trans (dvd_mul_left r q), mul_ne_zero hq.ne_zero hr⟩⟩
  | .inr d => ⟨d.val * q, Nat.mem_divisors.mpr ⟨by
      rw [mul_comm q r]; exact Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors d.property) (dvd_refl q),
      mul_ne_zero hq.ne_zero hr⟩⟩

private theorem primeDivisorEmbedding_bijective {q r : ℕ} (hq : q.Prime) (hr : r ≠ 0)
    (hqr : q.Coprime r) : Function.Bijective (primeDivisorEmbedding hq hr) := by
  refine ⟨?_, ?_⟩
  · rintro (a | a) (b | b) he
    · have h : a.val = b.val := congrArg (fun d : I[q * r] => d.val) he
      exact congrArg Sum.inl (Subtype.ext h)
    · have h : a.val = b.val * q := congrArg Subtype.val he
      have hqa : q ∣ a.val := h ▸ dvd_mul_left q b.val
      exact False.elim ((hq.coprime_iff_not_dvd.mp hqr) (hqa.trans (Nat.dvd_of_mem_divisors a.property)))
    · have h : a.val * q = b.val := congrArg Subtype.val he
      have hqb : q ∣ b.val := h ▸ dvd_mul_left q a.val
      exact False.elim ((hq.coprime_iff_not_dvd.mp hqr) (hqb.trans (Nat.dvd_of_mem_divisors b.property)))
    · have h : a.val * q = b.val * q := congrArg Subtype.val he
      exact congrArg Sum.inr (Subtype.ext (Nat.mul_right_cancel hq.pos h))
  · intro d
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors d.property)
    let b' : I[r] := ⟨b, Nat.mem_divisors.mpr ⟨hb, hr⟩⟩
    rcases hq.eq_one_or_self_of_dvd a ha with ha' | ha'
    · refine ⟨.inl b', Subtype.ext ?_⟩
      change b = d.val
      simpa only [ha', one_mul] using hab
    · refine ⟨.inr b', Subtype.ext ?_⟩
      change b * q = d.val
      simpa only [ha', mul_comm b q] using hab

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra ℤ_[p] k]

local notation "V[" n "]" => k ⊗[ℤ_[p]] TateModule p (JOne n)

/-- Pullback along the divisor-indexed map `q ↦ q^d`. -/
def oneDivisorDegeneracyTate (N M r : ℕ) (d : I[r]) : V[N] →ₗ[k] V[M] :=
  haveI : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  oneDegeneracyTate N M d.val p k 1

/-- Sum of the actual divisor-indexed pullbacks from the lower Tate module. -/
def oneDivisorDegeneracyTateSum (N M r : ℕ) : (I[r] → V[N]) →ₗ[k] V[M] :=
  ∑ d : I[r], (oneDivisorDegeneracyTate p k N M r d).comp (LinearMap.proj d)

omit [CharZero k] [IsAlgClosed k] in
@[simp] theorem oneDivisorDegeneracyTateSum_apply (N M r : ℕ) (x : I[r] → V[N]) :
    oneDivisorDegeneracyTateSum p k N M r x = ∑ d : I[r], oneDivisorDegeneracyTate p k N M r d (x d) := by
  simp only [oneDivisorDegeneracyTateSum, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

set_option linter.style.haveILetI false in
/-- The divisor-indexed geometric pullbacks are jointly injective when the
level ratio is squarefree and coprime to the lower level. -/
theorem oneDivisorDegeneracyTateSum_injective_of_squarefree (N : ℕ) [NeZero N] (r M : ℕ)
    (hM : M = N * r) (hs : Squarefree r) (hc : N.Coprime r) :
    Function.Injective (oneDivisorDegeneracyTateSum p k N M r) := by
  induction r using induction_on_primes generalizing M with
  | zero => exact False.elim (hs.ne_zero rfl)
  | one =>
    rw [mul_one] at hM
    subst M
    let d₁ : I[1] := ⟨1, Nat.mem_divisors.mpr ⟨dvd_refl 1, one_ne_zero⟩⟩
    have hOnly (d : I[1]) : d = d₁ := Subtype.ext (Nat.dvd_one.mp (Nat.dvd_of_mem_divisors d.property))
    have hsum (x : I[1] → V[N]) : oneDivisorDegeneracyTateSum p k N N 1 x =
        oneDivisorDegeneracyTate p k N N 1 d₁ (x d₁) := by
      rw [oneDivisorDegeneracyTateSum_apply]
      exact Finset.sum_eq_single d₁ (fun d _ hd => (hd (hOnly d)).elim) (fun hd => (hd (Finset.mem_univ _)).elim)
    intro x y heq
    rw [hsum, hsum] at heq
    have h : x d₁ = y d₁ := oneDegeneracyTate_injective N N 1 p k (by rw [mul_one]) 1 heq
    funext d
    simpa only [hOnly d] using h
  | prime_mul q r hq ih =>
    have hM' : M = (N * r) * q := hM.trans (by ring)
    clear hM
    subst M
    have hqr : q.Coprime r := Nat.coprime_of_squarefree_mul hs
    have hNr : N.Coprime r := hc.coprime_dvd_right (dvd_mul_left r q)
    have hNq : q.Coprime N := (hc.coprime_dvd_right (dvd_mul_right q r)).symm
    have hqNr : ¬ q ∣ N * r := hq.coprime_iff_not_dvd.mp (hNq.mul_right hqr)
    have hr : r ≠ 0 := hs.of_mul_right.ne_zero
    letI : NeZero r := ⟨hr⟩
    letI : NeZero (N * r) := NeZero.mul
    letI : NeZero q := ⟨hq.ne_zero⟩
    letI : Fact q.Prime := ⟨hq⟩
    letI : NeZero ((N * r) * q) := NeZero.mul
    let e := Equiv.ofBijective (primeDivisorEmbedding hq hr) (primeDivisorEmbedding_bijective hq hr hqr)
    let A := oneDegeneracyTate (N * r) ((N * r) * q) q p k 0
    let B := oneDegeneracyTate (N * r) ((N * r) * q) q p k 1
    let S := oneDivisorDegeneracyTateSum p k N (N * r) r
    have hA (d : I[r]) : A.comp (oneDivisorDegeneracyTate p k N (N * r) r d) =
        oneDivisorDegeneracyTate p k N ((N * r) * q) (q * r) (e (.inl d)) := by
      have hdiv : N * d.val ∣ N * r := Nat.mul_dvd_mul (dvd_refl N) (Nat.dvd_of_mem_divisors d.property)
      letI : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
      unfold A oneDivisorDegeneracyTate
      rw [oneDegeneracyTate_incl_eq_subst_one p k (dvd_refl ((N * r) * q))]
      change _ = oneDegeneracyTate N ((N * r) * q) d.val p k 1
      simpa only [mul_one] using oneDegeneracyTate_subst_comp p k hdiv
        (show (N * r) * 1 ∣ (N * r) * q by rw [mul_one]; exact dvd_mul_right _ _)
    have hB (d : I[r]) : B.comp (oneDivisorDegeneracyTate p k N (N * r) r d) =
        oneDivisorDegeneracyTate p k N ((N * r) * q) (q * r) (e (.inr d)) := by
      have hdiv : N * d.val ∣ N * r := Nat.mul_dvd_mul (dvd_refl N) (Nat.dvd_of_mem_divisors d.property)
      letI : NeZero d.val := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
      letI : NeZero (d.val * q) := NeZero.mul
      exact oneDegeneracyTate_subst_comp p k hdiv (dvd_refl ((N * r) * q))
    have hsum (x : I[q * r] → V[N]) :
        oneDivisorDegeneracyTateSum p k N ((N * r) * q) (q * r) x =
          A (S (fun d => x (e (.inl d)))) + B (S (fun d => x (e (.inr d)))) := by
      rw [oneDivisorDegeneracyTateSum_apply]
      have hre := Fintype.sum_equiv e
        (fun z => oneDivisorDegeneracyTate p k N ((N * r) * q) (q * r) (e z) (x (e z)))
        (fun d => oneDivisorDegeneracyTate p k N ((N * r) * q) (q * r) d (x d)) (fun _ => rfl)
      rw [← hre, Fintype.sum_sum_type]
      unfold S
      rw [oneDivisorDegeneracyTateSum_apply, oneDivisorDegeneracyTateSum_apply, map_sum, map_sum]
      congr 1
      · exact Finset.sum_congr rfl fun d _ => (LinearMap.congr_fun (hA d) _).symm
      · exact Finset.sum_congr rfl fun d _ => (LinearMap.congr_fun (hB d) _).symm
    intro x y he
    rw [hsum, hsum] at he
    have hEq : (S (fun d => x (e (.inl d))), S (fun d => x (e (.inr d)))) =
        (S (fun d => y (e (.inl d))), S (fun d => y (e (.inr d)))) := by
      apply onePrimeDegeneracyTateCoproduct_injective p k (N * r) q hqNr
      exact he
    have hPrev := ih (N * r) rfl hs.of_mul_right hNr
    have hL := hPrev (congrArg Prod.fst hEq)
    have hR := hPrev (congrArg Prod.snd hEq)
    funext d
    obtain ⟨z, rfl⟩ := e.surjective d
    rcases z with z | z
    · exact congrFun hL z
    · exact congrFun hR z

/-- Restriction to a Tate subspace or an intermediate Jacobian preserves the
joint injectivity once the divisor maps commute with the canonical comparisons. -/
theorem divisorDegeneracyCoproduct_injective_of_squarefree (N : ℕ) [NeZero N] (r M : ℕ)
    (hM : M = N * r) (hs : Squarefree r) (hc : N.Coprime r)
    {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (lower : U →ₗ[k] V[N]) (hlower : Function.Injective lower) (upper : W →ₗ[k] V[M])
    (D : I[r] → U →ₗ[k] W)
    (hD : ∀ d x, upper (D d x) = oneDivisorDegeneracyTate p k N M r d (lower x)) :
    Function.Injective ((∑ d : I[r], (D d).comp (LinearMap.proj d)) : (I[r] → U) →ₗ[k] W) := by
  let total : (I[r] → U) →ₗ[k] W := ∑ d : I[r], (D d).comp (LinearMap.proj d)
  have htotal (z : I[r] → U) : upper (total z) =
      oneDivisorDegeneracyTateSum p k N M r (fun d => lower (z d)) := by
    simp only [total, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      map_sum, hD, oneDivisorDegeneracyTateSum_apply]
  intro x y heq
  have hsum : oneDivisorDegeneracyTateSum p k N M r (fun d => lower (x d)) =
      oneDivisorDegeneracyTateSum p k N M r (fun d => lower (y d)) := by
    rw [← htotal, ← htotal]
    exact congrArg upper heq
  have h := oneDivisorDegeneracyTateSum_injective_of_squarefree p k N r M hM hs hc hsum
  funext d
  exact hlower (congrFun h d)

#print axioms oneDivisorDegeneracyTateSum_injective_of_squarefree
#print axioms divisorDegeneracyCoproduct_injective_of_squarefree

end
end Paper60.OggPort
