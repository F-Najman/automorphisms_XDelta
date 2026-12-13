import Paper60.CMBridgeWork.PrimitiveFiber

/-! # Exact conductor under the Chinese remainder theorem

The factor maps on residue units need not be assumed surjective. A complex
character factors through such a map exactly when it kills the kernel. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

variable {g : Ideal (𝓞 K)}

omit [NumberField K] in
theorem exact_iff_kernel (ρ : FinPart f) :
    Exact ρ ↔ ∀ (g : Ideal (𝓞 K)) (h : f ≤ g), (reduce h).ker ≤ ρ.ker → g = f := by
  constructor
  · intro he g h hk
    have hg (x y) (e : reduce h x = reduce h y) : ρ x = ρ y := by
      apply div_eq_one.mp
      rw [← map_div]
      exact hk (show x / y ∈ (reduce h).ker by simp [MonoidHom.mem_ker, e])
    obtain ⟨τ,hτ⟩ := CharacterExtension.extend _ _ hg
    exact he g h τ (MonoidHom.ext fun x ↦ (hτ x).symm)
  · rintro he g h τ rfl
    apply he g h
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]

omit [NumberField K] in
theorem reduce_one (h : f ≤ g) (u : (𝓞 K ⧸ f)ˣ) {a : 𝓞 K}
    (ha : Ideal.Quotient.mk f a = u.val) : reduce h u = 1 ↔ a-1 ∈ g := by
  rw [← Units.val_inj]
  change Ideal.Quotient.factor h u.val = 1 ↔ _
  rw [← ha, Ideal.Quotient.factor_mk, ← map_one (Ideal.Quotient.mk g), Ideal.Quotient.eq]

section Components
variable {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → Ideal (𝓞 K))
  (hc : Pairwise fun i j ↦ IsCoprime (F i) (F j)) (hf : f = ⨅ i, F i)

def rest (i : ι) := ⨅ j ∈ Finset.univ.erase i, F j

omit [NumberField K] in
theorem inf_rest (i : ι) : F i ⊓ rest F i = ⨅ j, F j := by
  apply le_antisymm
  · refine le_iInf fun j ↦ ?_
    by_cases h : j = i
    · exact h.symm ▸ inf_le_left
    · exact inf_le_right.trans (iInf₂_le j (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩))
  · exact le_inf (iInf_le F i) (le_iInf₂ fun j _ ↦ iInf_le F j)

include hc in
omit [NumberField K] in
theorem coprime_rest (i : ι) : F i ⊔ rest F i = ⊤ := by
  exact Ideal.sup_iInf_eq_top fun j hj ↦ Ideal.isCoprime_iff_sup_eq.mp
    (hc (Finset.mem_erase.mp hj).1.symm)

def crt : (𝓞 K ⧸ f)ˣ ≃* ∀ i, (𝓞 K ⧸ F i)ˣ :=
  (Units.mapEquiv ((Ideal.quotEquivOfEq hf).trans
    (Ideal.quotientInfRingEquivPiQuotient F hc)).toMulEquiv).trans MulEquiv.piUnits

def single (i : ι) : (𝓞 K ⧸ F i)ˣ →* (𝓞 K ⧸ f)ˣ :=
  (crt F hc hf).symm.toMonoidHom.comp
    (MonoidHom.mulSingle (fun j ↦ (𝓞 K ⧸ F j)ˣ) i)

omit [NumberField K] [DecidableEq ι] in
theorem crt_apply (u : (𝓞 K ⧸ f)ˣ) (i : ι) :
    crt F hc hf u i = reduce (hf.le.trans (iInf_le F i)) u := by
  apply Units.ext
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective u.val
  change Ideal.quotientInfRingEquivPiQuotient F hc (Ideal.quotEquivOfEq hf u.val) i =
    Ideal.Quotient.factor _ u.val
  rw [← ha,Ideal.quotEquivOfEq_mk,Ideal.Quotient.factor_mk]
  exact Ideal.quotientInfToPiQuotient_mk' F a i

omit [NumberField K] in
theorem crt_single (i : ι) (x : (𝓞 K ⧸ F i)ˣ) :
    crt F hc hf (single F hc hf i x) = Pi.mulSingle i x :=
  (crt F hc hf).apply_symm_apply _

omit [NumberField K] in
theorem eq_single_iff (i : ι) (u : (𝓞 K ⧸ f)ˣ) {a : 𝓞 K}
    (ha : Ideal.Quotient.mk f a = u.val) :
    single F hc hf i (crt F hc hf u i) = u ↔ a-1 ∈ rest F i := by
  rw [← (crt F hc hf).injective.eq_iff, crt_single,rest,Submodule.mem_iInf]
  constructor
  · intro he j
    rw [Submodule.mem_iInf]
    intro hj
    have h := (congrFun he j).symm
    rw [Pi.mulSingle_eq_of_ne (Finset.mem_erase.mp hj).1, crt_apply] at h
    exact (reduce_one _ _ ha).mp h
  · intro h
    funext j
    by_cases e : j = i
    · subst j; rw [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne e, crt_apply F hc hf u j, eq_comm, reduce_one _ _ ha]
      have hj := h j
      rw [Submodule.mem_iInf] at hj
      exact hj (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)

omit [NumberField K] [DecidableEq ι] in
theorem reduce_component (i : ι) (h : F i ≤ g) (u : (𝓞 K ⧸ f)ˣ) {a : 𝓞 K}
    (ha : Ideal.Quotient.mk f a = u.val) :
    reduce h (crt F hc hf u i) = 1 ↔ a-1 ∈ g := by
  apply reduce_one
  rw [crt_apply]
  change _ = Ideal.Quotient.factor _ u.val
  rw [← ha, Ideal.Quotient.factor_mk]

omit [NumberField K] in
theorem exact_crt (ρ : FinPart f) :
    Exact ρ ↔ ∀ i, Exact (ρ.comp (single F hc hf i)) := by
  simp only [exact_iff_kernel]
  constructor
  · intro he i g hg hk
    have hh : f ≤ g ⊓ rest F i := by
      rw [hf, ← inf_rest F i]
      exact inf_le_inf_right _ hg
    have eg : g ⊓ rest F i = f := by
      apply he _ hh
      intro u hu
      obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective u.val
      have ha' := (reduce_one hh u ha).mp (MonoidHom.mem_ker.mp hu)
      have e := (eq_single_iff F hc hf i u ha).mpr ha'.2
      have hi := hk (show crt F hc hf u i ∈ (reduce hg).ker from
        (reduce_component F hc hf i hg u ha).mpr ha'.1)
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply,e] at hi
      exact hi
    apply le_antisymm _ hg
    calc g = g * (F i ⊔ rest F i) := by rw [coprime_rest F hc, ← Ideal.one_eq_top, mul_one]
      _ ≤ F i := by
        rw [Ideal.mul_sup]
        exact sup_le Ideal.mul_le_right
          (Ideal.mul_le_inf.trans (eg.le.trans (hf.le.trans (iInf_le F i))))
  · intro he g hg hk
    apply le_antisymm _ hg
    rw [hf]
    refine le_iInf fun i ↦ ?_
    have hi : F i ⊔ g = F i := by
      apply he i _ le_sup_left
      intro x hx
      let u := single F hc hf i x
      obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective u.val
      have e : crt F hc hf u i = x := by unfold u; rw [crt_single, Pi.mulSingle_eq_same]
      have h₁ : a-1 ∈ F i ⊔ g := (reduce_component F hc hf i le_sup_left u ha).mp
        (by rw [e]; exact hx)
      have h₂ : a-1 ∈ rest F i := (eq_single_iff F hc hf i u ha).mp (by rw [e])
      have hle : (F i ⊔ g) ⊓ rest F i ≤ g := by
        rw [← Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr
          (top_unique ((coprime_rest F hc i).ge.trans (sup_le_sup_right le_sup_left _)))),
          Ideal.sup_mul]
        exact sup_le (Ideal.mul_le_inf.trans ((inf_rest F i).le.trans (hf.ge.trans hg)))
          Ideal.mul_le_left
      exact hk (show u ∈ (reduce hg).ker from (reduce_one _ u ha).mpr (hle ⟨h₁,h₂⟩))
    exact le_sup_right.trans hi.le

end Components

end
end Paper60.CMBridgeWork.IdealCharacters
