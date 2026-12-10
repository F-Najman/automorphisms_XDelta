import Paper60.Level63PassportPolynomials

/-! # Transport of marked rational places under Möbius changes of coordinate -/

namespace Paper60.Level63.Passport
open TauCeti BranchObstruction Polynomial Matrix
open scoped MatrixGroups
noncomputable section

variable {k : Type*} [Field k]

def chartPlace : Option k → Place k (RatFunc k)
  | none => Place.infty k
  | some t => finitePlace t

theorem chartPlace_injective : Function.Injective (chartPlace (k := k)) := by
  intro x y he
  cases x <;> cases y
  · rfl
  · exact False.elim (Place.adicOfIrreducible_ne_infty _ he.symm)
  · exact False.elim (Place.adicOfIrreducible_ne_infty _ he)
  · exact congrArg some (Place.adicOfIrreducible_X_sub_C_injective he)

private def linVal (a b : k) : Option k → k
  | none => a
  | some t => a*t+b

private def linearRat (a b : k) : RatFunc k := RatFunc.C a*RatFunc.X+RatFunc.C b

private theorem linAsPolynomial (a b : k) :
    linearRat a b = algebraMap k[X] (RatFunc k) (C a*X+C b) := by
  simp [linearRat]

private theorem linearRat_ne_zero {a b : k} (h : a ≠ 0 ∨ b ≠ 0) : linearRat a b ≠ 0 := by
  rw [linAsPolynomial, ne_eq, (IsFractionRing.injective k[X] (RatFunc k)).eq_iff' (map_zero _)]
  intro h0
  rcases h with ha | hb
  · apply ha
    simpa using congrArg (fun q : k[X] ↦ q.coeff 1) h0
  · apply hb
    simpa using congrArg (fun q : k[X] ↦ q.coeff 0) h0

open scoped Classical in
private theorem ord_linearRat (t : Option k) {a b : k} (h : a ≠ 0 ∨ b ≠ 0) :
    (chartPlace t).ord (linearRat a b) = (if linVal a b t = 0 then 1 else 0) -
      (if t = none then 1 else 0) := by
  classical
  by_cases ha : a = 0
  · subst a
    have hb := h.resolve_left (by simp)
    have hc : ∀ P : Place k (RatFunc k), P.ord (RatFunc.C b) = 0 := fun P ↦ P.ord_algebraMap _
    cases t <;> simp [linVal, linearRat, hb, hc]
  · cases t with
    | none =>
      rw [linAsPolynomial]
      simp only [chartPlace, linVal, Place.ord_infty,
        RatFunc.intDegree_polynomial, Polynomial.natDegree_linear ha]
      simp [ha]
    | some t =>
      let r := -b / a
      have hf : linearRat a b = RatFunc.C a*(RatFunc.X-RatFunc.C r) := by
        simp only [linearRat,r,map_div₀,map_neg]
        field_simp [(_root_.map_ne_zero _).mpr ha]
        ring
      have he : a*t+b = 0 ↔ t = r := by
        dsimp [r]
        rw [eq_div_iff ha]
        constructor <;> intro H <;> linear_combination H
      simp only [chartPlace, linVal, hf, Place.ord_mul _ ((_root_.map_ne_zero RatFunc.C).mpr ha)
        (TauCeti.RatFunc.X_sub_C_ne_zero r), Option.some_ne_none, ↓reduceIte, sub_zero, he]
      rw [show (finitePlace t).ord (RatFunc.C a) = 0 from (finitePlace t).ord_algebraMap _, zero_add]
      by_cases ht : t = r
      · subst t
        simp [Place.ord_adicOfIrreducible_X_sub_C_self]
      · rw [ite_eq_right ht, Place.ord_X_sub_C_eq_zero_of_ne r
          (fun H ↦ ht (Place.adicOfIrreducible_X_sub_C_injective H)) (Place.adicOfIrreducible_ne_infty _)]

private theorem exists_projectiveChange (e : RatFunc k ≃ₐ[k] RatFunc k) :
    ∃ a b c d : k, a*d-b*c ≠ 0 ∧ e.symm RatFunc.X = (linearRat a b)/(linearRat c d) := by
  obtain ⟨a,b,c,d,hd,he⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top
    (RatFunc.adjoin_apply_X_eq_top e.symm)
  exact ⟨a,b,c,d,hd,he.symm⟩

open scoped Classical in
private theorem pointImage (e : RatFunc k ≃ₐ[k] RatFunc k) {a b c d : k}
    (hdet : a*d-b*c ≠ 0) (he : e.symm RatFunc.X = linearRat a b/linearRat c d)
    (t : Option k) :
    (chartPlace t).map e =
      if linVal c d t = 0 then chartPlace none
      else chartPlace (some (linVal a b t / linVal c d t)) := by
  classical
  have hn : a ≠ 0 ∨ b ≠ 0 := by by_contra! h; simp [h.1,h.2] at hdet
  have hd : c ≠ 0 ∨ d ≠ 0 := by by_contra! h; simp [h.1,h.2] at hdet
  have hD := linearRat_ne_zero hd
  split_ifs with hz
  · have hN : linVal a b t ≠ 0 := by
      intro hN
      apply hdet
      cases t with
      | none => simp [linVal] at hN hz; simp [hN,hz]
      | some x =>
        change a*x+b = 0 at hN
        change c*x+d = 0 at hz
        linear_combination a*hz-c*hN
    apply Place.X_notMem_integers_iff_eq_infty.mp
    rw [Place.mem_integers_iff_ord_nonneg, Place.ord_map, he,
      Place.ord_div _ (linearRat_ne_zero hn) hD, ord_linearRat t hn, ord_linearRat t hd,
      ite_eq_right hN, ite_eq_left hz]
    omega
  · let v := linVal a b t / linVal c d t
    have hAB : a-v*c ≠ 0 ∨ b-v*d ≠ 0 := by
      by_contra! H
      exact hdet (by linear_combination d*H.1-c*H.2)
    have valzero : linVal (a-v*c) (b-v*d) t = 0 := by
      have h : v * linVal c d t = linVal a b t := div_mul_cancel₀ _ hz
      cases t <;> simp only [linVal] at * <;> linear_combination -h
    have hrat : e.symm (RatFunc.X-RatFunc.C v) =
        linearRat (a-v*c) (b-v*d) / linearRat c d := by
      rw [map_sub, he, show e.symm (RatFunc.C v) = RatFunc.C v from e.symm.commutes v]
      field_simp [hD]
      simp [linearRat]; ring
    change (chartPlace t).map e = finitePlace v
    apply Place.ord_X_sub_C_pos_iff.mp
    rw [Place.ord_map, hrat, Place.ord_div _ (linearRat_ne_zero hAB) hD,
      ord_linearRat t hAB, ord_linearRat t hd, ite_eq_left valzero, ite_eq_right hz]
    omega

/-- The projective change of variables induced by an arbitrary isomorphism of rational
function fields transports the vanishing of every binary quartic on rational places. -/
theorem exists_coordinateChange_carrying_zeros (e : RatFunc k ≃ₐ[k] RatFunc k) :
    ∃ g : PGL(2,k), ∀ (q : BinaryQuartic k) (t u : Option k),
      (chartPlace t).map e = chartPlace u → evalMarked q u = 0 →
        evalMarked (g • q) t = 0 := by
  classical
  obtain ⟨a,b,c,d,hdet,he⟩ := exists_projectiveChange e
  let M : Matrix (Fin 2) (Fin 2) k := !![a,c;b,d]
  let A := GeneralLinearGroup.mkOfDetNeZero M (by simpa [M,Matrix.det_fin_two, mul_comm c b] using hdet)
  refine ⟨ProjGenLinGroup.mk A, fun q t u hu hq ↦ ?_⟩
  let N := linVal a b t
  let D := linVal c d t
  have hv : q.eval N D = 0 := by
    rw [pointImage e hdet he] at hu
    by_cases hz : linVal c d t = 0
    · rw [ite_eq_left hz] at hu
      have h := chartPlace_injective hu
      subst u
      change q.eval 1 0 = 0 at hq
      change q.eval N (linVal c d t) = 0
      rw [hz]
      simp [BinaryQuartic.eval_def] at hq ⊢
      exact Or.inl hq
    · rw [ite_eq_right hz] at hu
      have h := chartPlace_injective hu
      subst u
      change q.eval (N/D) 1 = 0 at hq
      have hd : D ≠ 0 := hz
      have hh : q.eval N D = D^4 * q.eval (N/D) 1 := by
        simp only [BinaryQuartic.eval_def, one_pow, mul_one]
        field_simp [hd]
      rw [hh, hq, mul_zero]
  have hsub : evalMarked (BinaryQuartic.subst M q) t = q.eval N D := by
    cases t <;> simp [evalMarked,N,D,linVal,BinaryQuartic.eval_subst,M]
  have hscalar (t : Option k) (v : k) (f : BinaryQuartic k) :
      evalMarked (v • f) t = v * evalMarked f t := by cases t <;> simp [evalMarked]
  rw [BinaryQuartic.mk_smul, BinaryQuartic.twistedSMul_def, BinaryQuartic.smul_eq_subst, hscalar]
  change _ * evalMarked (BinaryQuartic.subst M q) t = 0
  rw [hsub,hv,mul_zero]

/-- A polynomial passport is incompatible with the four known marked places of the pencil
in any other rational coordinate. This formulation compares actual places by field maps. -/
theorem no_polynomialPassport_of_marked_places [CharZero k] [IsAlgClosed k]
    {n : ℕ} {l : List (Option k)} {p : k[X]} (hp : PolynomialPassport p n l)
    (e : RatFunc k ≃ₐ[k] RatFunc k) {r : k} (hr : r^2+12*r+144 = 0)
    (hm : ∀ t ∈ [none,some 20,some r,some (-12-r)],
      ∃ u ∈ l, (chartPlace t).map e = chartPlace u) : False := by
  obtain ⟨q,hq,hl⟩ := hp.normalized
  obtain ⟨g,hg⟩ := exists_coordinateChange_carrying_zeros e
  have hzero (t) (ht : t ∈ [none,some 20,some r,some (-12-r)]) :
      evalMarked (g • q) t = 0 := by
    obtain ⟨u,hu,heu⟩ := hm t ht
    exact hg q t u heu (hl u hu)
  exact no_normalizedMarkedFiber_of_four_zeros hq g hr (hzero none (by simp))
    (hzero (some 20) (by simp)) (hzero (some r) (by simp)) (hzero (some (-12-r)) (by simp))

/-- Coordinate-independent interface on an intermediate function field: it suffices to
identify the four pencil places as marked there, and to exhaust those marks in the normalized
chart. The chart transition itself is determined by the two field isomorphisms. -/
theorem no_polynomialPassport_of_middle_marks [CharZero k] [IsAlgClosed k]
    {E : Type*} [Field E] [Algebra k E] (pencil normalized : E ≃ₐ[k] RatFunc k)
    {n : ℕ} {l : List (Option k)} {p : k[X]} (hp : PolynomialPassport p n l)
    (marked : Place k E → Prop) {r : k} (hr : r^2+12*r+144 = 0)
    (source : ∀ t ∈ [none,some 20,some r,some (-12-r)], marked ((chartPlace t).map pencil.symm))
    (target : ∀ P, marked P → ∃ u ∈ l, P.map normalized = chartPlace u) : False := by
  apply no_polynomialPassport_of_marked_places hp (pencil.symm.trans normalized) hr
  intro t ht
  obtain ⟨u,hu,he⟩ := target _ (source t ht)
  exact ⟨u, hu, (Place.map_map _ _ _).symm.trans he⟩

end
end Paper60.Level63.Passport
