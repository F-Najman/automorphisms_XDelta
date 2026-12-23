import MFLemma82

/-! # Lemma 8.2(b): a general criterion for `SmallShared`

Worker 3, Paper 60 (Najman et al., "Automorphisms of the modular curves X_Δ(N)").

`Paper60.Forget.SmallShared R Δ'` asks for the sum `S` of the shared geometric isotypic
components (images of primitive central cuts with nonzero projection to both `J^H` and `A`)
to have dimension `d` with `2 d < g - 1`.

The criterion proved here (`smallShared_of_cut`): let `Q` be a geometric central cut
(`Blocks.Cut`) and suppose that on the complementary cut `Q.other` the deck norm commutes
with every geometric endomorphism (`NormCommutesOn`). Then every shared primitive cut lies in
`Q`, so `S ⊆ Q`, and `dim S ≤ dim Q`. If `2 dim Q < g - 1`, then `SmallShared R Δ'`.

A second sufficient condition (`normCommutesOn_of_pure`): the complementary part is covered by
two cuts, one inside `J^H` (killed by the complement projector) and one inside `A` (killed by
the norm). This is the shape of the two applications N = 128, 144, where `Q` is the part with
CM by the shared field `F` and the complement is the non-CM part (inside `J^H`) plus the part
with CM by the other field (inside `A`). -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Lemma82

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.Descent Paper60.OggPort Paper60.OggHecke Paper60.SectionSeven
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open Paper60.Forget Paper60.Forget.Blocks Paper60.CMComparison GoodReductionJacobian
open scoped MatrixGroups Classical TensorProduct

local notation "Qbar" => AlgebraicClosure ℚ

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "EndJ" => AddMonoid.End (JH N Δ)
local notation "Ga" => ((B Δ) ≃ₐ[Qbar] (B Δ))

/-! ### Integer scalars on `AddMonoid.End` commute with composition -/

instance endSMulComm (M : Type) [AddCommGroup M] :
    SMulCommClass ℤ (AddMonoid.End M) (AddMonoid.End M) :=
  ⟨fun n f g => by
    ext x
    change n • f (g x) = f (n • g x)
    rw [map_zsmul]⟩

instance endScalarTower (M : Type) [AddCommGroup M] :
    IsScalarTower ℤ (AddMonoid.End M) (AddMonoid.End M) :=
  ⟨fun n f g => by
    ext x
    rfl⟩

/-! ### Cancelling integer scalars (the geometric points are divisible) -/

omit [NeZero N] in
theorem zsmul_apply' (n : ℤ) (f : EndJ) (x : JH N Δ) : (n • f) x = n • f x := rfl

omit [NeZero N] in
theorem zsmul_zsmul_end (m n : ℤ) (f : EndJ) : m • n • f = (m * n) • f := by
  ext x
  change m • n • f x = (m * n) • f x
  rw [smul_smul]

theorem cancel_scale {f : EndJ} {n : ℤ} (hn : n ≠ 0) (h : n • f = 0) : f = 0 := by
  ext x
  obtain ⟨y, rfl⟩ := CMOperator.divisible n hn x
  rw [map_zsmul, ← zsmul_apply', h]
  rfl

theorem cancel_eq {f g : EndJ} {n : ℤ} (hn : n ≠ 0) (h : n • f = n • g) : f = g :=
  sub_eq_zero.mp (cancel_scale hn (by rw [smul_sub, h, sub_self]))

/-! ### The deck group of order two -/

theorem exists_deck (hc : Nat.card (Deck.group N Δ Δ') = 2) :
    ∃ d : Ga, d ∈ Deck.group N Δ Δ' ∧ d ≠ 1 ∧ d * d = 1 := by
  have : Nontrivial (Deck.group N Δ Δ') := by
    rw [← Finite.one_lt_card_iff_nontrivial, hc]; norm_num
  obtain ⟨⟨d, hd⟩, hne⟩ := exists_ne (1 : Deck.group N Δ Δ')
  refine ⟨d, hd, fun h => hne (Subtype.ext h), ?_⟩
  have h2 := pow_card_eq_one' (G := Deck.group N Δ Δ') (x := ⟨d, hd⟩)
  rw [hc, pow_two] at h2
  exact congrArg Subtype.val h2

theorem norm_sq (hc : Nat.card (Deck.group N Δ Δ') = 2) :
    Images.norm N Δ Δ' * Images.norm N Δ Δ' = (2 : ℤ) • Images.norm N Δ Δ' := by
  obtain ⟨d, hd, hne, hdd⟩ := exists_deck hc
  ext x
  change Images.norm N Δ Δ' (Images.norm N Δ Δ' x) = (2 : ℤ) • Images.norm N Δ Δ' x
  have inv : move d (move d x) = x := by
    rw [← move_prod, hdd, move_one]
  rw [norm_two hc d hd hne, norm_two hc d hd hne, map_add, inv, two_zsmul]
  abel

theorem complement_eq (hc : Nat.card (Deck.group N Δ Δ') = 2) :
    Images.complement N Δ Δ' = (2 : ℤ) • (1 : EndJ) - Images.norm N Δ Δ' := by
  unfold Images.complement
  rw [hc]
  rfl

/-! ### The commutation hypothesis -/

/-- On the image of `r`, the deck norm commutes with every geometric endomorphism. -/
def NormCommutesOn (I : PicModel ↥(xHFunctionFieldBar N Δ)) (Δ' : Subgroup (ZMod N)ˣ) (r : EndJ) : Prop :=
  ∀ v, I.fourier.Algebraic v →
    Images.norm N Δ Δ' * v * r = v * Images.norm N Δ Δ' * r

variable {I : PicModel ↥(xHFunctionFieldBar N Δ)}

/-- A primitive central cut inside a cut on which the norm commutes with all geometric
endomorphisms is not shared: the norm restricted to it is itself central, so by primitivity
it is `0` or twice the identity. -/
theorem not_shared_of_le (hc : Nat.card (Deck.group N Δ Δ') = 2) (Q : Cut I)
    (hQ : NormCommutesOn I Δ' Q.op) (P : Cut I) (hP : P.Primitive)
    (hle : P.op.range ≤ Q.op.range) : ¬ P.Shared Δ' := by
  let nm := Images.norm N Δ Δ'
  have hnm : I.fourier.Algebraic nm := Images.norm_algebraic I Δ'
  have hQP : Q.op * P.op = Q.scale • P.op := (P.le_iff_op Q).mp hle
  have hPn : P.op * nm = nm * P.op := P.central nm hnm
  have comm : ∀ v, I.fourier.Algebraic v → nm * v * P.op = v * nm * P.op := by
    intro v hv
    have h : nm * v * Q.op * P.op = v * nm * Q.op * P.op := by rw [hQ v hv]
    simp only [mul_assoc] at h
    rw [hQP, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm] at h
    have := cancel_eq Q.nz h
    simpa only [mul_assoc] using this
  have hsq : nm * P.op * (nm * P.op) = (2 * P.scale) • (nm * P.op) := by
    have e1 : nm * P.op * (nm * P.op) = nm * nm * (P.op * P.op) := by
      rw [show nm * P.op * (nm * P.op) = nm * (P.op * nm) * P.op by simp only [mul_assoc], hPn]
      simp only [mul_assoc]
    rw [e1, P.square, norm_sq hc, mul_smul_comm, smul_mul_assoc, zsmul_zsmul_end, mul_comm P.scale]
  have hcen : ∀ v, I.fourier.Algebraic v → nm * P.op * v = v * (nm * P.op) := by
    intro v hv
    rw [mul_assoc, P.central v hv, ← mul_assoc nm v P.op, comm v hv, mul_assoc v nm P.op]
  let C : Cut I :=
    { op := nm * P.op
      scale := 2 * P.scale
      nz := mul_ne_zero two_ne_zero P.nz
      alg := hnm.mul P.alg
      square := hsq
      central := hcen }
  have hPC : P.op * C.op = P.scale • (nm * P.op) := by
    change P.op * (nm * P.op) = _
    rw [← mul_assoc, hPn, mul_assoc, P.square, mul_smul_comm]
  rintro ⟨hs₁, hs₂⟩
  rcases hP.2 C with h | h
  · rw [hPC] at h
    exact hs₁ (cancel_scale P.nz h)
  · rw [hPC] at h
    change P.scale • (nm * P.op) = (2 * P.scale) • P.op at h
    rw [mul_comm, ← zsmul_zsmul_end] at h
    have e : nm * P.op = (2 : ℤ) • P.op := cancel_eq P.nz h
    apply hs₂
    rw [complement_eq hc]
    ext x
    have hx : nm (P.op x) = (2 : ℤ) • P.op x := DFunLike.congr_fun e x
    change (2 : ℤ) • P.op x - nm (P.op x) = 0
    rw [hx, sub_self]

/-- A primitive cut lies in `Q` or in its complement. -/
theorem primitive_le (Q P : Cut I) (hP : P.Primitive) :
    P.op.range ≤ Q.op.range ∨ P.op.range ≤ Q.other.op.range := by
  rcases hP.2 Q with h | h
  · exact Or.inr (P.le_other Q (fun x => by
      change (Q.op * P.op) x = 0
      rw [Q.central _ P.alg, h]
      rfl))
  · exact Or.inl ((P.le_iff_op Q).mpr ((Q.central _ P.alg).trans h))

/-! ### No shared component below a cut -/

/-- No primitive central cut inside `R` is shared between `J^H` and `A`. -/
def NoSharedBelow (Δ' : Subgroup (ZMod N)ˣ) (R : Cut I) : Prop :=
  ∀ P : Cut I, P.Primitive → P.op.range ≤ R.op.range → ¬ P.Shared Δ'

theorem noSharedBelow_of_normCommutesOn (hc : Nat.card (Deck.group N Δ Δ') = 2) (R : Cut I)
    (hR : NormCommutesOn I Δ' R.op) : NoSharedBelow Δ' R :=
  fun P hP hle => not_shared_of_le hc R hR P hP hle

/-- If `R` is covered by a cut `X` inside `J^H` (killed by the complement projector) and a
cut `Y` inside `A` (killed by the norm), no primitive cut inside `R` is shared. -/
theorem noSharedBelow_of_cover (R X Y : Cut I)
    (hcov : R.op.range ≤ X.op.range ⊔ Y.op.range)
    (hX : Images.complement N Δ Δ' * X.op = 0) (hY : Images.norm N Δ Δ' * Y.op = 0) :
    NoSharedBelow Δ' R := by
  intro P hP hle hs
  rcases primitive_le X P hP with hPX | hPX
  · apply hs.2
    ext x
    obtain ⟨y, hy⟩ := hPX (show P.op x ∈ P.op.range from ⟨x, rfl⟩)
    change Images.complement N Δ Δ' (P.op x) = 0
    rw [← hy]
    exact DFunLike.congr_fun hX y
  rcases primitive_le Y P hP with hPY | hPY
  · apply hs.1
    ext x
    obtain ⟨y, hy⟩ := hPY (show P.op x ∈ P.op.range from ⟨x, rfl⟩)
    change Images.norm N Δ Δ' (P.op x) = 0
    rw [← hy]
    exact DFunLike.congr_fun hY y
  -- `P` kills both `X` and `Y`, hence kills its own image
  have kX : ∀ z ∈ X.op.range, P.op z = 0 := by
    rintro _ ⟨y, rfl⟩
    have := (P.le_iff_op X.other).mp hPX
    have e : P.op * X.op = 0 := by
      rcases hP.2 X with h | h
      · exact h
      · exfalso
        apply hP.1
        apply cancel_scale X.nz
        have h2 : X.other.op * P.op = X.scale • P.op := this
        -- `P = (X.scale•1 - X) P`, and `X P = X.scale • P`, so `X.scale • P = 0`
        have h3 : X.op * P.op = X.scale • P.op := (X.central _ P.alg).trans h
        ext w
        have a := DFunLike.congr_fun h2 w
        have b := DFunLike.congr_fun h3 w
        change X.scale • P.op w - X.op (P.op w) = X.scale • P.op w at a
        change X.op (P.op w) = X.scale • P.op w at b
        change X.scale • P.op w = 0
        rw [b, sub_self] at a
        exact a.symm
    exact DFunLike.congr_fun e y
  have kY : ∀ z ∈ Y.op.range, P.op z = 0 := by
    rintro _ ⟨y, rfl⟩
    have := (P.le_iff_op Y.other).mp hPY
    have e : P.op * Y.op = 0 := by
      rcases hP.2 Y with h | h
      · exact h
      · exfalso
        apply hP.1
        apply cancel_scale Y.nz
        have h2 : Y.other.op * P.op = Y.scale • P.op := this
        have h3 : Y.op * P.op = Y.scale • P.op := (Y.central _ P.alg).trans h
        ext w
        have a := DFunLike.congr_fun h2 w
        have b := DFunLike.congr_fun h3 w
        change Y.scale • P.op w - Y.op (P.op w) = Y.scale • P.op w at a
        change Y.op (P.op w) = Y.scale • P.op w at b
        change Y.scale • P.op w = 0
        rw [b, sub_self] at a
        exact a.symm
    exact DFunLike.congr_fun e y
  apply hP.1
  apply cancel_scale P.nz
  ext x
  change P.scale • P.op x = 0
  have hx := hcov (hle (show P.op x ∈ P.op.range from ⟨x, rfl⟩))
  rw [← P.scale_on (show P.op x ∈ P.op.range from ⟨x, rfl⟩)]
  obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp hx
  rw [← hab, map_add, kX a ha, kY b hb, add_zero]

/-- Every shared primitive cut lies in `Q` when nothing below `Q.other` is shared. -/
theorem sharedPart_le (Q : Cut I) (hQ : NoSharedBelow Δ' Q.other) :
    sharedPart I Δ' ≤ Q.op.range :=
  iSup_le fun P => iSup_le fun hP =>
    (primitive_le Q P hP.1).resolve_right fun h => hQ P hP.1 h hP.2

/-! ### Dimension of the shared factor through Tate ranks -/

section TateRank
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of K)}

/-- The integral `p`-adic Tate module of an abelian scheme of relative dimension `d`, given by
an additive model of its geometric points, is free of rank `2 d`
(the integral version of `Paper60.Fixed.rank_of_points`, with the same proof). -/
theorem tate_spec_of_points (G : RelativeGroupLaw K f) (hc : G.IsCommutative)
    (hA : AbelianSchemePropertyBundle K f) (d : ℕ) [SmoothOfRelativeDimension d f]
    {M : Type} [AddCommGroup M] (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f ≃ M)
    (hadd : ∀ x y, e (G.mul (𝟙 _) x y) = e x + e y) (p : ℕ) [Fact p.Prime] :
    Module.Finite ℤ_[p] (TateModule p M) ∧ Module.Free ℤ_[p] (TateModule p M) ∧
      Module.finrank ℤ_[p] (TateModule p M) = 2 * d := by
  have one : e (G.one (𝟙 _)) = 0 := by
    apply add_left_cancel (a := e (G.one (𝟙 _)))
    rw [← hadd, G.one_mul, add_zero]
  have nsmul (n : ℕ) (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f) :
      e (G.nsmul (𝟙 _) n x) = n • e x := by
    induction n with
    | zero => rw [G.nsmul_zero, one, zero_smul]
    | succ n ih => rw [G.nsmul_succ, hadd, ih, succ_nsmul]
  have card (n : ℕ) (hn : n ≠ 0) :
      Nat.card (Submodule.torsionBy ℤ M (n : ℤ)) = n ^ (2 * d) := by
    have h := RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero
      K f G hc hA d n (by exact_mod_cast hn)
    rw [← h]
    apply Eq.symm
    apply Nat.card_congr
    refine Equiv.subtypeEquiv e ?_
    intro x
    change G.nsmul (𝟙 _) n x = G.one (𝟙 _) ↔ (n : ℤ) • e x = 0
    rw [← e.injective.eq_iff, nsmul, one, natCast_zsmul]
  have h := TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq p M (2 * d)
    (fun n => card _ (pow_ne_zero n (Fact.out : p.Prime).ne_zero))
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end TateRank

local notation "Lp" => PadicAlgCl 2

/-- An abelian subvariety contained in the image of a central cut `Q` has dimension at most
half the Tate rank `Q.size` of `Q`. -/
theorem two_dim_le_size (Q : Cut I) {s : EndJ} (S : Factor I.fourier s) (d : ℕ)
    [SmoothOfRelativeDimension d S.b] (h : s.range ≤ Q.op.range) : 2 * d ≤ Q.size := by
  obtain ⟨hfin, hfree, hrk⟩ :=
    tate_spec_of_points S.law S.comm S.abelian d S.points S.points_add 2
  let i := PeriodTate.tateMap 2 s.range.subtype
  have hi : Function.Injective i := PeriodTate.tateMap_injective _ Subtype.val_injective
  have : Module.Flat ℤ_[2] Lp := Module.Flat.trans ℤ_[2] ℚ_[2] Lp
  let iL := i.baseChange Lp
  have hiL : Function.Injective iL := Module.Flat.lTensor_preserves_injective_linearMap i hi
  have hQs : (Q.scale : Lp) ≠ 0 := by exact_mod_cast Q.nz
  have hle : LinearMap.range iL ≤ LinearMap.range (extendedAction Δ 2 Lp Q.op) := by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul c z =>
      refine ⟨((Q.scale : Lp)⁻¹ * c) ⊗ₜ i z, ?_⟩
      have hz : JH.tateEnd N Δ 2 Q.op (i z) = Q.scale • i z := by
        apply Subtype.ext
        funext n
        change Q.op (((z : ℕ → s.range) n : s.range) : JH N Δ) =
          Q.scale • (((z : ℕ → s.range) n : s.range) : JH N Δ)
        exact Q.scale_on (h ((z : ℕ → s.range) n).2)
      rw [extendedAction_apply, LinearMap.baseChange_tmul, hz]
      change ((Q.scale : Lp)⁻¹ * c) ⊗ₜ[ℤ_[2]] (Q.scale • i z) = c ⊗ₜ[ℤ_[2]] i z
      have e : Q.scale • i z = ((Q.scale : ℤ_[2]) • i z) :=
        (Int.cast_smul_eq_zsmul ℤ_[2] _ _).symm
      rw [e, ← TensorProduct.smul_tmul]
      congr 1
      rw [Algebra.smul_def, map_intCast, ← mul_assoc, mul_inv_cancel₀ hQs, one_mul]
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have hfinJ : Module.Finite ℤ_[2] (TateModule 2 (JH N Δ)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N 2 Δ).1
  have h1 : Module.finrank Lp (Lp ⊗[ℤ_[2]] TateModule 2 s.range) = 2 * d := by
    rw [Module.finrank_baseChange, hrk]
  have h2 := LinearMap.finrank_range_of_inj hiL
  have h3 := Submodule.finrank_mono hle
  unfold Cut.size
  omega

/-! ### The criterion -/

/-- **General criterion for Lemma 8.2(b).** If no primitive central cut below `Q.other` is
shared and the Tate rank of the central cut `Q` is at most `2 k` with `2 k < g - 1`, then the
hypothesis `SmallShared R Δ'` of Lemma 8.2(b) holds. -/
theorem smallShared_of_size (R : RationalCurve N Δ κ) (hI : I.C = R.fibre.model)
    (Q : Cut I) (hQ : NoSharedBelow Δ' Q.other) (k : ℕ) (hk : Q.size ≤ 2 * k)
    (hg : 2 * k < genusFF Qbar (B Δ) - 1) : SmallShared R Δ' := by
  obtain ⟨P, S, d, hP, hd⟩ := shared_exists I Δ'
  refine ⟨I, hI, P.op, S, d, hP, hd, ?_⟩
  have := two_dim_le_size Q S d (hP ▸ sharedPart_le Q hQ)
  omega

/-- Variant with the commutation hypothesis of the coordinator's formulation. -/
theorem smallShared_of_normCommutes (R : RationalCurve N Δ κ) (hI : I.C = R.fibre.model)
    (hc : Nat.card (Deck.group N Δ Δ') = 2)
    (Q : Cut I) (hQ : NormCommutesOn I Δ' Q.other.op) (k : ℕ) (hk : Q.size ≤ 2 * k)
    (hg : 2 * k < genusFF Qbar (B Δ) - 1) : SmallShared R Δ' :=
  smallShared_of_size R hI Q (noSharedBelow_of_normCommutesOn hc _ hQ) k hk hg

#print axioms not_shared_of_le
#print axioms noSharedBelow_of_cover
#print axioms sharedPart_le
#print axioms two_dim_le_size
#print axioms smallShared_of_size
#print axioms smallShared_of_normCommutes

end Paper60.Lemma82
