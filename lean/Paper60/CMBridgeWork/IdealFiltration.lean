import Paper60.CMBridgeWork.ResidueProduct

/-! # The congruence filtration on the units of a residue ring

Here `LocalShape` records only ideal arithmetic. Its instances for quadratic
fields are constructed from ordinary prime ideal factorization. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

open LocalCharacterCount

omit [NumberField K] in
theorem ker_mono {g b : Ideal (𝓞 K)} (hg : f ≤ g) (hb : f ≤ b) (h : g ≤ b) :
    (reduce hg).ker ≤ (reduce hb).ker := by
  intro u hu
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective u.val
  exact (reduce_one hb u ha).mpr (h ((reduce_one hg u ha).mp hu))

omit [NumberField K] in
/-- The two one-step congruence conditions generate their joint relaxation.
Lift the factors from the intersection quotient, where they are explicit. -/
theorem ker_sup {g b : Ideal (𝓞 K)} (hg : f ≤ g) (hb : f ≤ b)
    (hs : Function.Surjective (reduce (le_inf hg hb))) :
    (reduce hg).ker ⊔ (reduce hb).ker = (reduce (hg.trans (le_sup_left (b := b)))).ker := by
  refine le_antisymm (sup_le (ker_mono _ _ le_sup_left) (ker_mono _ _ le_sup_right)) ?_
  intro u hu
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective u.val
  have h := (reduce_one (hg.trans (le_sup_left (b := b))) u ha).mp hu
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp h
  let t := 1+x
  have ht : t-1 ∈ g := by simpa [t]
  have hy' : t-a ∈ b := by rw [show t-a = -y by unfold t; linear_combination hxy]; exact b.neg_mem hy
  have hg' : IsCoprime (span {t}) g := by
    rw [Ideal.isCoprime_iff_sup_eq, ← unit_iff, Ideal.Quotient.eq.mpr ht, map_one]
    exact isUnit_one
  have hb' : IsCoprime (span {t}) b := by
    rw [Ideal.isCoprime_iff_sup_eq, ← unit_iff,Ideal.Quotient.eq.mpr hy']
    have hv : Ideal.Quotient.mk b a = (reduce hb u).val := by
      change _ = Ideal.Quotient.factor hb u.val
      rw [← ha,Ideal.Quotient.factor_mk]
    rw [hv]
    exact (reduce hb u).isUnit
  have ht' : IsUnit (Ideal.Quotient.mk (g ⊓ b) t) := unit_iff.mpr (top_unique
    ((Ideal.isCoprime_iff_sup_eq.mp (hg'.mul_right hb')).ge.trans
      (sup_le_sup_left Ideal.mul_le_inf _)))
  obtain ⟨v,hv⟩ := hs ht'.unit
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective v.val
  have hzt : z-t ∈ g ⊓ b := by
    apply Ideal.Quotient.eq.mp
    have H := congrArg Units.val hv
    change Ideal.Quotient.factor _ v.val = Ideal.Quotient.mk _ t at H
    rw [← hz,Ideal.Quotient.factor_mk] at H
    exact H
  have hvg : v ∈ (reduce hg).ker :=
    (reduce_one hg v hz).mpr (by rw [← sub_add_sub_cancel z t 1]; exact g.add_mem hzt.1 ht)
  have hvb : reduce hb v = reduce hb u := by
    apply Units.ext
    change Ideal.Quotient.factor hb v.val = Ideal.Quotient.factor hb u.val
    rw [← hz,← ha,Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq,
      ← sub_add_sub_cancel z t a]
    exact b.add_mem hzt.2 hy'
  exact Subgroup.mem_sup.mpr ⟨v,hvg,v⁻¹*u,by simp [MonoidHom.mem_ker,hvb],by simp⟩

def maxIndex (k : ℕ) : LocalSplit → ℕ × ℕ
  | .split => (k,k)
  | .ram => (2*k,0)
  | .inert => (k,0)

structure LocalShape (K : Type) [Field K] [NumberField K] (p : ℕ) (t : LocalSplit) where
  J : ℕ × ℕ → Ideal (𝓞 K)
  anti : Antitone J
  inf : ∀ a b, J (a ⊓ b) = J a ⊔ J b
  sup : ∀ a b, J (a ⊔ b) = J a ⊓ J b
  inj : Set.InjOn J {a | IsLocalIdeal t a}
  cover : ∀ a, IsLocalIdeal t a → ∀ g, J a ≤ g → ∃ b ≤ a, g = J b
  base : ∀ k, J (maxIndex k t) = span {((p : 𝓞 K)^k)}
  norm : ∀ a, IsLocalIdeal t a → absNorm (J a) = p ^ normExp t a
  units : ∀ a, IsLocalIdeal t a → Nat.card (𝓞 K ⧸ J a)ˣ = unitIndex p t a
  contraction : ∀ a, IsLocalIdeal t a → ∀ z : ℤ,
    (z : 𝓞 K) ∈ J a ↔ ((p ^ vExp t a : ℕ) : ℤ) ∣ z
  onto : ∀ a b (h : b ≤ a), Function.Surjective (reduce (anti h))

namespace LocalShape
variable {p k : ℕ} {t : LocalSplit} (S : LocalShape K p t)

def U (a b : ℕ × ℕ) := (reduce (S.anti (inf_le_left (a := a) (b := b)))).ker

theorem U_eq {a b : ℕ × ℕ} (h : b ≤ a) : S.U a b = (reduce (S.anti h)).ker := by
  unfold U
  generalize_proofs hp
  have e : a ⊓ b = b := inf_eq_right.mpr h
  exact (show ∀ x (hx : x ≤ a), x = b → (reduce (S.anti hx)).ker =
    (reduce (S.anti h)).ker from fun x hx ex ↦ by subst x; rfl) _ inf_le_left e

theorem U_sup (a b c : ℕ × ℕ) : S.U a b ⊔ S.U a c = S.U a (b ⊓ c) := by
  have r : Function.Surjective (reduce (le_inf
      (S.anti (show a ⊓ b ≤ a from inf_le_left)) (S.anti (show a ⊓ c ≤ a from inf_le_left)))) := by
    have hh := S.onto a ((a ⊓ b) ⊔ (a ⊓ c)) (sup_le inf_le_left inf_le_left)
    revert hh
    generalize_proofs h'
    revert h'
    rw [S.sup]
    exact fun _ h ↦ h
  unfold U
  rw [ker_sup _ _ r]
  have e : S.J (a ⊓ (b ⊓ c)) = S.J (a ⊓ b) ⊔ S.J (a ⊓ c) := by
    rw [← S.inf]
    congr 1
    exact (inf_inf_distrib_left a b c)
  exact (show ∀ I J (hi : S.J a ≤ I) (hj : S.J a ≤ J), J = I →
    (reduce hi).ker = (reduce hj).ker from fun I J hi hj he ↦ by subst J; rfl) _ _ _ _ e

theorem valid_of_le {a b : ℕ × ℕ} (ha : IsLocalIdeal t a) (h : b ≤ a) : IsLocalIdeal t b := by
  rcases ha with h' | h'
  · exact Or.inl h'
  · exact Or.inr (Nat.eq_zero_of_le_zero ((Prod.mk_le_mk.mp h).2.trans_eq h'))

theorem exact_local {a : ℕ × ℕ} (ha : IsLocalIdeal t a) (ρ : FinPart (S.J a)) :
    Exact ρ ↔ HasConductor t (S.U a) ρ a := by
  rw [exact_iff_kernel]
  constructor
  · intro he
    constructor
    · rw [S.U_eq le_rfl]
      intro x hx
      have ex : x = 1 := by
        obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective x.val
        apply Units.ext
        rw [← hz]
        exact (Ideal.Quotient.eq.mpr ((reduce_one _ _ hz).mp hx)).trans (map_one _)
      rw [ex]; exact ρ.ker.one_mem
    · intro b hb h hn hk
      rw [S.U_eq h] at hk
      exact hn (S.inj hb ha (he _ _ hk))
  · intro he g hg hk
    obtain ⟨b,hb,rfl⟩ := S.cover a ha g hg
    by_cases h : b = a
    · rw [h]
    · exact (he.2 b (valid_of_le ha hb) hb h (by rw [S.U_eq hb]; exact hk)).elim

end LocalShape

end
end Paper60.CMBridgeWork.IdealCharacters
