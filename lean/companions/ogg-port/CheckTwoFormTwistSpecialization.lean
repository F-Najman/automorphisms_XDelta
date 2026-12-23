import CheckNewformMultiplicity
import CheckPrimitiveNewformRepresentationTauCeti

/-! Simultaneous comparison of arithmetic eigensystems with complex newforms
using a single coefficient embedding. A specialization of one coefficient
ring alone need not agree with a separately chosen specialization of another. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open CohCarrier ModularFormClass HeckeRing.GL2
open scoped TensorProduct Matrix

noncomputable section

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ}
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]

local notation "C" => CuspForm (GammaH M H) 2

omit [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] in
/-- For any fixed embedding into the complex numbers, every arithmetic
Hecke and diamond character occurs in the classical primitive basis. -/
theorem exists_primitiveForm_of_fixed_embedding (ι : k →+* ℂ)
    (a : IntermediateTateEigencharacters M H S p k) :
    ∃ (L : ℕ) (hL : L ∣ M) (ε : DirichletCharacter ℂ L)
      (g : CuspForm (CongruenceSubgroup.Gamma1 L) 2),
      CuspForm.IsPrimitiveForm ε g ∧
      (∀ u : (ZMod M)ˣ, u ∈ H → DirichletCharacter.changeLevel hL ε (u : ZMod M) = 1) ∧
      ∀ j, primitivePacket M S hL ε g j = ι (a.val j) := by
  classical
  obtain ⟨n, A, eC, eT, hC, hT⟩ := exists_integral_goodOperator_matrices M H S p k
  obtain ⟨m, levels, hlevels, chars, forms, G, hprim, _, htriv, _, hli, hspan, hHecke, hdiamond, _⟩ :=
    CuspForm.exists_isPrimitiveForm_basis_gammaH_and_heckeTLinH_and_diamondLinH_and_heckeULinH_apply
      M H 2
  let D (i : Fin m) := ↥(M / levels i).divisors
  let α := Σ i, D i
  let packets (j : GoodHeckeGen M S) (i : Fin m) :=
    primitivePacket M S (hlevels i) (chars i) (forms i) j
  let b₀ : Module.Basis α ℂ C := Module.Basis.mk hli hspan.ge
  let two := (Equiv.prodCongr finTwoEquiv (Equiv.refl α)).trans (Equiv.boolProdEquivSum α)
  let b : Module.Basis (Fin 2 × α) ℂ (Fin n → ℂ) := ((b₀.prod b₀).reindex two.symm).map eC
  have hb₀ (j : GoodHeckeGen M S) (v : α) :
      cuspHeckeGenerator M H S j (b₀ v) = packets j v.1 • b₀ v := by
    have hd := (Nat.mem_divisors.mp v.2.property).1
    have hb : b₀ v = G v.1 v.2 := congrFun (Module.Basis.coe_mk hli hspan.ge) v
    rw [hb]
    rcases j with ℓ | u
    · exact hHecke ℓ ℓ.property.1 ℓ.property.2.1 v.1 v.2 hd
    · exact hdiamond u v.1 v.2 hd
  have hb (j : GoodHeckeGen M S) (v : Fin 2 × α) :
      ((A j).map (Int.castRingHom ℂ)).mulVec (b v) = packets j v.2.1 • b v := by
    rw [show b v = eC ((b₀.prod b₀) (two v)) by simp [b], ← hC, ← map_smul]
    apply congrArg eC
    rcases v with ⟨i, v⟩
    change LinearMap.prodMap (cuspHeckeGenerator M H S j) (cuspHeckeGenerator M H S j)
      ((b₀.prod b₀) (two (i, v))) = packets j v.1 • (b₀.prod b₀) (two (i, v))
    cases hi : finTwoEquiv i <;> simp [two, Equiv.boolProdEquivSum, hi, hb₀]
  let A' (j : GoodHeckeGen M S) := (A j).map (Int.castRingHom k)
  have hAC (j : GoodHeckeGen M S) : (A' j).map ι = (A j).map (Int.castRingHom ℂ) := by
    ext i l
    exact map_intCast ι _
  let f := RingHom.id k
  let T (j : GoodHeckeGen M S) := ((A' j).map f)ᵀ
  have hAT (j : GoodHeckeGen M S) : T j = ((A j)ᵀ).map (Int.castRingHom k) := by
    ext i l
    rfl
  have hdim := OldformMultiplicity.finrank_jointEigenspace_transpose_eq_card_of_basis
    ι f ι.injective Function.injective_id A' a.val b (fun j v => packets j v.2.1)
    (fun j v => by rw [hAC]; exact hb j v)
  have hpos : 0 < Module.finrank k (OldformMultiplicity.jointEigenspace T a.val) := by
    obtain ⟨v, hmem, hv⟩ := (Submodule.ne_bot_iff _).mp a.property
    have hc := mem_heckeEigenspace_iff.mp hmem
    have hmem' : eT v ∈ OldformMultiplicity.jointEigenspace T a.val := by
      simp only [OldformMultiplicity.jointEigenspace, Submodule.mem_iInf,
        Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, hAT, ← hT, hc, map_smul, implies_true]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨eT v, hmem'⟩, fun h => hv (eT.injective ((congrArg Subtype.val h).trans eT.map_zero.symm))⟩
  obtain ⟨⟨⟨_, i, _⟩, hi⟩⟩ := (Nat.card_pos_iff.mp (hpos.trans_eq hdim)).1
  exact ⟨levels i, hlevels i, chars i, forms i, hprim i, htriv i, hi⟩

omit [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k] in
/-- On X₀ the complex form can be taken to have trivial character. -/
theorem exists_top_newform_of_fixed_embedding (ι : k →+* ℂ)
    (a : IntermediateTateEigencharacters M ⊤ S p k) :
    ∃ (L : ℕ) (_ : L ∣ M) (_ : NeZero L) (g : Newform L 2), g.χ = 1 ∧
      ∀ (q : ℕ) (hq : q.Prime) (hqM : ¬ q ∣ M) (hqS : q ∉ S),
        qCoeff g.toCuspForm q = ι (a.val (.inl ⟨q, hq, hqM, hqS⟩)) := by
  obtain ⟨L, hL, ε, g, hg, htriv, h⟩ := exists_primitiveForm_of_fixed_embedding ι a
  let : NeZero L := ⟨by rintro rfl; exact NeZero.ne M (zero_dvd_iff.mp hL)⟩
  have hε : ε = 1 := by
    ext u
    obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hL u
    rw [MulChar.one_apply_coe]
    simpa only [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val] using
      htriv v (Subgroup.mem_top v)
  obtain ⟨F, hF, hFχ⟩ := exists_tauceti_newform_eq_of_flt_isPrimitiveForm hg
  refine ⟨L, hL, inferInstance, F, ?_, ?_⟩
  · rw [← F.dirichletLift_equivToUnitHom, hFχ, hε, MulChar.equivToUnitHom_one]
  · intro q hq hqM hqS
    rw [hF]
    exact h (.inl ⟨q, hq, hqM, hqS⟩)

#print axioms exists_primitiveForm_of_fixed_embedding
#print axioms exists_top_newform_of_fixed_embedding

end
end Paper60.OggPort
