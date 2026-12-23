import Paper60.SectionSeven.Brandt.GramTheta
import Paper60.SectionSeven.Brandt.ThetaCusp
import Paper60.SectionSeven.Brandt.Shell
import Paper60.SectionSeven.Brandt.RationalTrace

/-! # Cusp forms from differences of quaternary theta series

A `CountedGram p T` is a certified Gram matrix of level `p` together with its shell counts up to
norm `2T`, checked by kernel evaluation of `boxCounts`. The difference of the theta series of two
such matrices is a cusp form on `Γ₀(p)` whose first `T + 1` Fourier coefficients are the
differences of the counts.
-/

namespace Paper60.SectionSeven.Brandt

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion TauCeti TauCeti.IntegralLattice
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open scoped Matrix

/-- A certified Gram matrix with its shell counts up to norm `2T`. -/
structure CountedGram (p T : ℕ) extends PrimeGram p where
  B : Fin 4 → ℕ
  counts : List ℕ
  hB : ∀ i, H i i * (2 * T) < (p : ℤ) * ((B i : ℤ) + 1) ^ 2
  hcounts : boxCounts G B T = counts

variable {p T : ℕ} [hp : Fact p.Prime]

theorem CountedGram.card (c : CountedGram p T) {n : ℕ} (hn : n ≤ T) :
    Nat.card {v : Fin 4 → ℤ // v ⬝ᵥ (c.G *ᵥ v) = 2 * n} = c.counts.getD n 0 := by
  rw [← c.hcounts]
  exact card_shell_eq c.G c.B T (box_of_cert c.G c.H p hp.out.pos c.symm c.mul
    (psd_of_ldl c.G c.U c.D (fun i ↦ (c.posD i).le) c.ldl) c.B T c.hB) hn

omit hp in
theorem PrimeGram.covolume_realModel (c : PrimeGram p)
    [MeasurableSpace (c.lattice.RealModelSpace c.isPosDef)]
    [BorelSpace (c.lattice.RealModelSpace c.isPosDef)] :
    ZLattice.covolume (c.lattice.realModel c.isPosDef) = p := by
  have hdet : ZLattice.det (c.lattice.realModel c.isPosDef) = (p : ℝ) ^ 2 := by
    rw [det_realModel, c.determinant_lattice]
    push_cast
    rfl
  have hpos := ZLattice.covolume_pos (c.lattice.realModel c.isPosDef) MeasureTheory.volume
  rw [ZLattice.det_def] at hdet
  exact (pow_left_inj₀ hpos.le (Nat.cast_nonneg p) two_ne_zero).mp hdet

/-- The cusp form `θ_a - θ_b` on `Γ₀(p)`. -/
noncomputable def thetaDiff (a b : CountedGram p T) : SH (Gamma0 p) :=
  letI : MeasurableSpace (a.lattice.RealModelSpace a.isPosDef) := borel _
  haveI : BorelSpace (a.lattice.RealModelSpace a.isPosDef) := ⟨rfl⟩
  letI : MeasurableSpace (b.lattice.RealModelSpace b.isPosDef) := borel _
  haveI : BorelSpace (b.lattice.RealModelSpace b.isPosDef) := ⟨rfl⟩
  thetaCuspDiff hp.out a.thetaForm b.thetaForm (a.lattice.realModel a.isPosDef)
    (b.lattice.realModel b.isPosDef) a.finrank_realModelSpace b.finrank_realModelSpace
    (a.covolume_realModel.trans b.covolume_realModel.symm) a.coe_thetaForm b.coe_thetaForm

/-- Integer coefficients of `θ_a - θ_b`. -/
def countDiff (a b : CountedGram p T) (n : ℕ) : ℤ :=
  (a.counts.getD n 0 : ℤ) - (b.counts.getD n 0 : ℤ)

theorem coeffLin_thetaDiff (a b : CountedGram p T) {n : ℕ} (hn : n ≤ T) :
    coeffLin p n (thetaDiff a b) = (countDiff a b n : ℂ) := by
  let _ : MeasurableSpace (a.lattice.RealModelSpace a.isPosDef) := borel _
  have _ : BorelSpace (a.lattice.RealModelSpace a.isPosDef) := ⟨rfl⟩
  let _ : MeasurableSpace (b.lattice.RealModelSpace b.isPosDef) := borel _
  have _ : BorelSpace (b.lattice.RealModelSpace b.isPosDef) := ⟨rfl⟩
  rw [thetaDiff, coeffLin_thetaCuspDiff, a.coeff_thetaForm, b.coeff_thetaForm, a.card hn,
    b.card hn, countDiff]
  push_cast
  rfl

end Paper60.SectionSeven.Brandt
