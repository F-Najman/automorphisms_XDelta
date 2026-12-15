import CheckRibetFrobeniusChoice
import CheckRibetRay
import Paper60.CMBridgeWork.RayRecover

/-! # Relabelling the two Euler roots from a matching Hecke character

The sum and product of a pair determine it up to interchanging its entries.
Thus control of one matching character suffices for every choice of embedding
and every Tate character satisfying the stated Frobenius conditions.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Paper60.OggPort
open CMBridgeWork CMBridgeWork.RibetRestriction CMBridgeWork.IdealCharacters
open CongruenceSubgroup HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti.Multiquadratic ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

noncomputable section
local notation "ℚbar" => AlgebraicClosure ℚ
open NumberField Ideal CMThetaForms TauCeti
open scoped NumberField Classical

namespace Ribet
variable {N D : ℕ} [NeZero N] {K : Type} [Field K] [NumberField K]
    (hd : Int.IsFundamentalDiscr (-(D : ℤ))) [NeZero (-(D : ℤ)).natAbs]
    (κ : CyclotomicField (-(D : ℤ)).natAbs ℚ →ₐ[ℚ] ℚbar)
    {p : ℕ} [Fact p.Prime]

local notation "k" => PadicAlgCl p
local notation "U" => MonoidHom.ker (cmSign hd κ)

variable {ι : ℂ ≃+* PadicAlgCl p} {ψ : (cmSign hd κ).ker →* (PadicAlgCl p)ˣ}
    {g : Newform N 2} {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

private def rootLabel (ι : ℂ ≃+* k) (ψ : U →* kˣ) (ξ : HeckeChar K σ f) (ℓ : ℕ) : Bool :=
  if hs : frob ℓ ∈ U then decide (ι (ξ.toFun (first K ℓ)) = (ψ ⟨_,hs⟩ : k)) else false

private theorem same_roots {F : Type*} [Field F] {a b u v : F}
    (ht : a + b = u + v) (hd : a * b = u * v) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have he : (a-u)*(a-v) = 0 := by linear_combination a*ht - hd
  rcases mul_eq_zero.mp he with h | h
  · exact Or.inl ⟨sub_eq_zero.mp h, by linear_combination ht-h⟩
  · exact Or.inr ⟨sub_eq_zero.mp h, by linear_combination ht-h⟩

private theorem relabel_at_prime (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hc : ℓ.Coprime N) (hℓD : ¬ ℓ ∣ D) (hne : ℓ ≠ p)
    (ht : qCoeff g.toCuspForm ℓ = thetaCoeff ξ ℓ)
    (hdm : (g.χ (ZMod.unitOfCoprime ℓ hc) : ℂ) * ℓ =
      (kroneckerSym (-(D : ℤ)) ℓ : ℂ) * ξ.toFun (span {(ℓ : 𝓞 K)}))
    {R : Ideal (𝓞 K)} (hr : R.IsPrime) (hm : (ℓ : 𝓞 K) ∈ R) :
    ξ.toFun R = (weight hd κ ι ψ (rootLabel hd κ ι ψ ξ) R : ℂ) := by
  have hN := hℓ.coprime_iff_not_dvd.mp hc
  obtain ⟨A,hA,hF⟩ := frob_good hℓ
  have hs := cmSign_frobenius hd κ hℓ (by simpa) A hA _ hF
  rw [← g.dirichletLift_apply_of_coprime hc,mul_comm (g.dirichletLift _)] at hdm
  apply ι.injective
  rcases Int.units_eq_one_or (cmSign hd κ (frob ℓ)) with h | h
  · have hs' : kroneckerSym (-(D : ℤ)) ℓ = 1 := by rw [← hs,h]; rfl
    have hu := MonoidHom.mem_ker.mpr h
    obtain ⟨Q,hQ⟩ := first_spec hK hD hℓ hs'
    have hor := pair_options hℓ hQ hr hm
    obtain ⟨hp,hq,hPQ,np,nq,hfac⟩ := hQ
    have hn : absNorm R = ℓ := hor.elim (fun h => h ▸ np) (fun h => h ▸ nq)
    obtain ⟨htr,hdet⟩ := hg.split ℓ hℓ hN hne A hA _ hF hu _ (other_outside hd κ)
      (conjugate hd κ ⟨_,hu⟩).property
    rw [thetaCoeff_split_prime ξ hℓ _ Q hp hq hPQ np nq hfac] at ht
    rw [hs',Int.cast_one,one_mul,hfac,ξ.map_mul] at hdm
    have ht' := (congrArg ι ht.symm).trans htr
    have hd' := (congrArg ι hdm.symm)
    rw [map_add] at ht'
    rw [map_mul, map_mul, map_natCast] at hd'
    have hd'' := hd'.trans hdet
    rw [weight_split hd κ _ hℓ hu hn,rootLabel,dite_eq_left hu]
    rcases same_roots ht' hd'' with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rcases hor with rfl | rfl <;> simp [ha,hb,hPQ.symm,conjugate]
    · by_cases he : ι (ξ.toFun (first K ℓ)) = (ψ ⟨_,hu⟩ : k)
      · have he' := he.symm.trans ha
        rcases hor with rfl | rfl <;> simp [he,hb,hPQ.symm,conjugate,← he']
      · rw [decide_eq_false he]
        rcases hor with rfl | rfl <;> simp [hPQ.symm,ha,hb,conjugate]
  · have hs' : kroneckerSym (-(D : ℤ)) ℓ = -1 := by rw [← hs,h]; rfl
    have hu : frob ℓ ∉ U := by rw [MonoidHom.mem_ker,h]; decide
    obtain ⟨hp,hn⟩ := inert_prime_ideal hK hD hℓ (by simp [DimensionBridge.splitType,hs'])
    obtain ⟨_,hdet⟩ := hg.inert ℓ hℓ hN hne A hA _ hF hu (sq_mem hd κ _)
    have he := (hp.isMaximal (absNorm_eq_zero_iff.not.mp
      (hn.trans_ne (pow_ne_zero _ hℓ.ne_zero)))).eq_of_le hr.ne_top
      ((span_singleton_le_iff_mem R).mpr hm)
    rw [← he, weight_inert hd κ _ hn]
    rw [hs',Int.cast_neg,Int.cast_one,neg_one_mul] at hdm
    have heq := congrArg ι hdm
    rw [map_mul, map_natCast, map_neg] at heq
    exact neg_injective (heq.symm.trans hdet)


/-- The ray relation is necessary for *every* Tate character with the right
Euler polynomials once one Hecke character of bounded conductor matches. -/
theorem rayBound_of_match (hg : CMFrobenius hd κ g p ι.toRingHom ψ)
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ))
    {ξ : HeckeChar K σ f} (hf : D * absNorm f ∣ N) (hm : MatchesAway g ξ) :
    RayBound σ hd κ N ι ψ := by
  obtain ⟨S,hS⟩ := (matchesAway_iff_trace_det hK hD g ξ).mp hm
  let T := S.filter Nat.Prime
  let n := (N*D*p) * ∏ ℓ ∈ T, ℓ
  have hn0 : n ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (NeZero.ne N)
    (by simpa using NeZero.ne (-(D:ℤ)).natAbs)) (Fact.out (p:=p.Prime)).ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun ℓ h => (Finset.mem_filter.mp h).2.ne_zero)
  have hpn : p ∣ n := (dvd_mul_left _ (N*D)).trans (dvd_mul_right _ _)
  have hn' := lt_of_lt_of_le (Fact.out (p:=p.Prime)).one_lt
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn)
  have hf0 : f ≠ ⊥ := by
    intro h
    rw [h,absNorm_bot,mul_zero] at hf
    exact NeZero.ne N (Nat.eq_zero_of_zero_dvd hf)
  let l := rootLabel hd κ ι ψ ξ
  obtain ⟨b,hb,hb',hle,hray⟩ := rayRelation_of_away ξ hf0 (weight hd κ ι ψ l) n hn0 hn' <| by
    intro R hr hr0 h
    obtain ⟨ℓ,hℓ,hmem,hgood⟩ := prime_below hr hr0 h
    have hND : N * D ∣ n := (dvd_mul_right _ p).trans (dvd_mul_right _ _)
    have hc : ℓ.Coprime N := hℓ.coprime_iff_not_dvd.mpr fun h =>
      hgood (h.trans ((dvd_mul_right _ _).trans hND))
    have hℓD : ¬ ℓ ∣ D := fun h => hgood (h.trans ((dvd_mul_left _ _).trans hND))
    have hne : ℓ ≠ p := fun e => hgood (e.symm ▸ hpn)
    have hℓS : ℓ ∉ S := fun hs => hgood ((Finset.dvd_prod_of_mem id
      (show ℓ ∈ T from Finset.mem_filter.mpr ⟨hs,hℓ⟩)).trans (dvd_mul_left _ _))
    obtain ⟨ht,hdm⟩ := hS ℓ hℓ hc hℓD hℓS
    exact relabel_at_prime hd κ hg hK hD ξ hℓ hc hℓD hne ht hdm hr hmem
  exact ⟨b,f,l,hb,hb',hle,hf,hray⟩

#print axioms rayBound_of_match

end Ribet
end
end Paper60.OggPort
