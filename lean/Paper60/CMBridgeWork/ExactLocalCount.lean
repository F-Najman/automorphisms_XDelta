import Paper60.CMBridgeWork.IdealFiltration

/-! # Evaluation of the finite count at a rational prime -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms
open scoped NumberField nonZeroDivisors
noncomputable section

variable {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

open LocalCharacterCount

namespace LocalShape
variable {p k : ℕ} {t : LocalSplit} (S : LocalShape K p t)

theorem v_le {a b : ℕ × ℕ} (h : normExp t a ≤ k) (hb : b ≤ a) : vExp t b ≤ k := by
  obtain ⟨h₁,h₂⟩ := Prod.mk_le_mk.mp hb
  cases t <;> simp only [normExp,vExp] at * <;> omega

theorem norm_dvd {a : ℕ × ℕ} (ha : IsLocalIdeal t a) (h : normExp t a ≤ k) :
    absNorm (S.J a) ∣ p ^ k := by
  rw [S.norm a ha]
  exact pow_dvd_pow _ h

theorem local_kernel [Fact p.Prime] {a b : ℕ × ℕ} (ha : IsLocalIdeal t a)
    (h : normExp t a ≤ k) (hb : b ≤ a) :
    ((QuotientGroup.mk' (S.U a b)).comp (integers (S.norm_dvd ha h))).ker =
      (ZMod.unitsMap (pow_dvd_pow p (v_le h hb))).ker := by
  ext u
  let z : ℤ := (u : ZMod (p ^ k)).val
  have hz : (z : ZMod (p ^ k)) = u.val := by simp [z]
  rw [MonoidHom.mem_ker,MonoidHom.comp_apply,QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff,S.U_eq hb,MonoidHom.mem_ker,
    reduce_one _ _ (integers_apply _ u z hz).symm,MonoidHom.mem_ker]
  rw [← Int.cast_one (R := 𝓞 K), ← Int.cast_sub, S.contraction b (valid_of_le ha hb),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,sub_eq_zero,
    ← Units.val_inj]
  exact eq_iff_eq_cancel_right.mpr (intCast_eq_unitsMap _ u _ hz)

def data [Fact p.Prime] {a : ℕ × ℕ} (ha : IsLocalIdeal t a) (h : normExp t a ≤ k) :
    LocalUnitData p k t a where
  G := (𝓞 K ⧸ S.J a)ˣ
  finite := by
    have hn : S.J a ≠ ⊥ := by
      intro e
      have h' := S.norm a ha
      rw [e,absNorm_bot] at h'
      exact (pow_ne_zero _ (Fact.out (p := p.Prime)).ne_zero) h'.symm
    have := Ring.HasFiniteQuotients.finiteQuotient hn
    infer_instance
  j := integers (S.norm_dvd ha h)
  U := S.U a
  anti := fun _ _ e ↦ ker_mono _ _ (S.anti (inf_le_inf_left _ e))
  sup := fun _ i j ↦ by
    rw [S.U_sup, show ((i,j+1) ⊓ (i+1,j) : ℕ × ℕ) = (i,j) by
      ext <;> simp]
  v_le := fun _ e ↦ v_le h e
  card_quot := fun b hb hb' ↦ by
    rw [S.U_eq hb, Nat.card_congr
      (QuotientGroup.quotientKerEquivOfSurjective _ (S.onto a b hb)).toEquiv]
    exact S.units b hb'
  ker_eq := fun _ hb _ ↦ S.local_kernel ha h hb

theorem count [Fact p.Prime] {a : ℕ × ℕ} (ha : IsLocalIdeal t a)
    (h : normExp t a ≤ k) (ψ : DirichletCharacter ℂ (p ^ k)) :
    (Nat.card (LocalAllowed (S.norm_dvd ha h) ψ) : ℤ) =
      eLocal p t (condExpOf p ψ) a := by
  rw [← ncard_exactSet_eq_eLocal (S.data ha h) ψ ha, ← Nat.card_coe_set_eq]
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro ρ
  exact (and_congr (S.exact_local ha ρ) Iff.rfl).trans and_comm

end LocalShape

end
end Paper60.CMBridgeWork.IdealCharacters
