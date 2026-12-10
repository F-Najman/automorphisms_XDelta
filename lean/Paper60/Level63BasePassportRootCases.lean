import Paper60.Level63BasePassportRoots
import Paper60.Level63PassportPolynomials

/-! The four actual polynomial root patterns after labeling the intermediate fibers.

Codex's `Level63PassportRootCases` transported verbatim to the pencil of `X₀(63)`: `CoverField`,
`pencilField`, `fullMeromorphicFixedField` are replaced by `BaseField`, `basePencilField`,
`baseFixedField` (namespace `Paper60.Level63.Base`). -/

namespace Paper60.Level63.Base

open TauCeti Polynomial
open scoped Paper60.Level63 Classical Polynomial

noncomputable section

set_option linter.concreteInstances false
variable [IsGalois basePencilField BaseField]

private theorem namedSource_finite {f g : Passport.Fiber}
    (b : NamedPencilFiber f) (pole : NamedPencilFiber g)
    (h : f.downstairs ≠ g.downstairs)
    (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (j k : Fin 3)
    (i : Fin (f.count j)) (l : Fin (g.count k))
    (hPole : (pole.source k l).map e = Place.infty ℂ) :
    (b.source j i).map e ≠ Place.infty ℂ :=
  fun he ↦ namedSources_ne_of_different_targets b pole h j k i l
    ((Place.mapEquiv e).injective (he.trans hPole.symm))

/-- The degree-2 subfield map, with its exact zero and one fibers. -/
theorem actual_roots_index_two
    (hm : PencilBranchSignature)
    (first : NamedPencilFiber ⟨2,0,2,0⟩) (middle : NamedPencilFiber ⟨4,0,1,0⟩)
    (last : NamedPencilFiber ⟨6,0,0,1⟩) :
    ∃ (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (p : ℂ[X]),
      p.natDegree = 2 ∧ p.roots = weightedRoots [(0,2)] ∧
      (p-1).roots = weightedRoots [(1,1), (chartValue e (first.source 1 ⟨1, by decide⟩),1)] ∧
      (last.source 2 ⟨0, by decide⟩).map e = Place.infty ℂ ∧
      (middle.source 1 ⟨0, by decide⟩).map e = Passport.finitePlace 0 ∧
      (first.source 1 ⟨0, by decide⟩).map e = Passport.finitePlace 1 := by
  obtain ⟨d,e,p,_,hd0,hd1,hp,hz,ho,hdeg,hr⟩ :=
    polynomial_chart_from_named_fibers first middle last (by decide) (by decide) (by decide)
      hm (by decide) 2 ⟨0, by decide⟩ (middle.source 1 ⟨0, by decide⟩) (first.source 1 ⟨0, by decide⟩)
      (namedSources_ne_of_different_targets middle first (by decide) 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (namedSources_ne_of_different_targets middle last (by decide) 1 2 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (namedSources_ne_of_different_targets first last (by decide) 1 2 ⟨0, by decide⟩ ⟨0, by decide⟩)
  have hDegree : p.natDegree = 2 := hdeg
  have zeroChart := chartValue_eq_of_map e _ 0 hz
  have oneChart := chartValue_eq_of_map e _ 1 ho
  have hZero : p.roots = weightedRoots [(0,2)] := by
    have h := roots_eq_chartValues d e p middle.target 0 hd0 hr
      [(middle.source 1 ⟨0, by decide⟩, 2)]
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
          List.not_mem_nil,
          not_false_eq_true, true_and])
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst x
        exact ⟨middle.source_restrict 1 ⟨0, by decide⟩,
          namedSource_finite middle last (by decide) e 1 2 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          middle.source_localDegree 1 ⟨0, by decide⟩⟩
        ) (by rw [hDegree]; rfl)
    simpa only [List.map_cons, List.map_nil, Prod.fst, Prod.snd, map_zero, sub_zero, zeroChart] using h
  have distinct_1_0_1 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (first.source_injective 1 he)
  have hOne : (p-1).roots = weightedRoots [(1,1), (chartValue e (first.source 1 ⟨1, by decide⟩),1)] := by
    have h := roots_eq_chartValues d e p first.target 1 hd1 hr
      [(first.source 1 ⟨0, by decide⟩, 1), (first.source 1 ⟨1, by decide⟩, 1)]
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
          List.not_mem_nil, List.mem_cons, or_false,
          not_false_eq_true, true_and, distinct_1_0_1])
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨first.source_restrict 1 ⟨0, by decide⟩,
          namedSource_finite first last (by decide) e 1 2 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 1 ⟨0, by decide⟩⟩
        · exact ⟨first.source_restrict 1 ⟨1, by decide⟩,
          namedSource_finite first last (by decide) e 1 2 ⟨1, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 1 ⟨1, by decide⟩⟩
        ) (by rw [hDegree]; rfl)
    simpa only [List.map_cons, List.map_nil, Prod.fst, Prod.snd, map_one, oneChart] using h
  exact ⟨e,p,hDegree,hZero,hOne,hp,hz,ho⟩

/-- The degree-3 subfield map, with its exact zero and one fibers. -/
theorem actual_roots_index_three
    (hm : PencilBranchSignature)
    (first : NamedPencilFiber ⟨2,0,3,0⟩) (middle : NamedPencilFiber ⟨3,1,0,0⟩)
    (last : NamedPencilFiber ⟨9,0,0,1⟩) :
    ∃ (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (p : ℂ[X]),
      p.natDegree = 3 ∧ p.roots = weightedRoots [(0,3)] ∧
      (p-1).roots = weightedRoots [(1,1), (chartValue e (first.source 1 ⟨1, by decide⟩),1), (chartValue e (first.source 1 ⟨2, by decide⟩),1)] ∧
      (last.source 2 ⟨0, by decide⟩).map e = Place.infty ℂ ∧
      (middle.source 0 ⟨0, by decide⟩).map e = Passport.finitePlace 0 ∧
      (first.source 1 ⟨0, by decide⟩).map e = Passport.finitePlace 1 := by
  obtain ⟨d,e,p,_,hd0,hd1,hp,hz,ho,hdeg,hr⟩ :=
    polynomial_chart_from_named_fibers first middle last (by decide) (by decide) (by decide)
      hm (by decide) 2 ⟨0, by decide⟩ (middle.source 0 ⟨0, by decide⟩) (first.source 1 ⟨0, by decide⟩)
      (namedSources_ne_of_different_targets middle first (by decide) 0 1 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (namedSources_ne_of_different_targets middle last (by decide) 0 2 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (namedSources_ne_of_different_targets first last (by decide) 1 2 ⟨0, by decide⟩ ⟨0, by decide⟩)
  have hDegree : p.natDegree = 3 := hdeg
  have zeroChart := chartValue_eq_of_map e _ 0 hz
  have oneChart := chartValue_eq_of_map e _ 1 ho
  have hZero : p.roots = weightedRoots [(0,3)] := by
    have h := roots_eq_chartValues d e p middle.target 0 hd0 hr
      [(middle.source 0 ⟨0, by decide⟩, 3)]
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
          List.not_mem_nil,
          not_false_eq_true, true_and])
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        subst x
        exact ⟨middle.source_restrict 0 ⟨0, by decide⟩,
          namedSource_finite middle last (by decide) e 0 2 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          middle.source_localDegree 0 ⟨0, by decide⟩⟩
        ) (by rw [hDegree]; rfl)
    simpa only [List.map_cons, List.map_nil, Prod.fst, Prod.snd, map_zero, sub_zero, zeroChart] using h
  have distinct_1_0_1 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 3) ≠ 1) (first.source_injective 1 he)
  have distinct_1_0_2 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 3) ≠ 2) (first.source_injective 1 he)
  have distinct_1_1_2 : first.source 1 ⟨1, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    fun he ↦ (by decide : (1 : Fin 3) ≠ 2) (first.source_injective 1 he)
  have hOne : (p-1).roots = weightedRoots [(1,1), (chartValue e (first.source 1 ⟨1, by decide⟩),1), (chartValue e (first.source 1 ⟨2, by decide⟩),1)] := by
    have h := roots_eq_chartValues d e p first.target 1 hd1 hr
      [(first.source 1 ⟨0, by decide⟩, 1), (first.source 1 ⟨1, by decide⟩, 1), (first.source 1 ⟨2, by decide⟩, 1)]
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
          List.not_mem_nil, List.mem_cons, or_false,
          not_false_eq_true, true_and, distinct_1_0_1, distinct_1_0_2, distinct_1_1_2])
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨first.source_restrict 1 ⟨0, by decide⟩,
          namedSource_finite first last (by decide) e 1 2 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 1 ⟨0, by decide⟩⟩
        · exact ⟨first.source_restrict 1 ⟨1, by decide⟩,
          namedSource_finite first last (by decide) e 1 2 ⟨1, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 1 ⟨1, by decide⟩⟩
        · exact ⟨first.source_restrict 1 ⟨2, by decide⟩,
          namedSource_finite first last (by decide) e 1 2 ⟨2, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 1 ⟨2, by decide⟩⟩
        ) (by rw [hDegree]; rfl)
    simpa only [List.map_cons, List.map_nil, Prod.fst, Prod.snd, map_one, oneChart] using h
  exact ⟨e,p,hDegree,hZero,hOne,hp,hz,ho⟩

/-- The degree-4 subfield map, with its exact zero and one fibers. -/
theorem actual_roots_index_four
    (hm : PencilBranchSignature)
    (first : NamedPencilFiber ⟨2,1,2,0⟩) (middle : NamedPencilFiber ⟨3,1,0,1⟩)
    (last : NamedPencilFiber ⟨8,0,1,0⟩) :
    ∃ (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (p : ℂ[X]),
      p.natDegree = 4 ∧ p.roots = weightedRoots [(0,3), (1,1)] ∧
      (p-1).roots = weightedRoots [(chartValue e (first.source 0 ⟨0, by decide⟩),2), (chartValue e (first.source 1 ⟨0, by decide⟩),1), (chartValue e (first.source 1 ⟨1, by decide⟩),1)] ∧
      (last.source 1 ⟨0, by decide⟩).map e = Place.infty ℂ ∧
      (middle.source 0 ⟨0, by decide⟩).map e = Passport.finitePlace 0 ∧
      (middle.source 2 ⟨0, by decide⟩).map e = Passport.finitePlace 1 := by
  obtain ⟨d,e,p,_,hd0,hd1,hp,hz,ho,hdeg,hr⟩ :=
    polynomial_chart_from_named_fibers first middle last (by decide) (by decide) (by decide)
      hm (by decide) 1 ⟨0, by decide⟩ (middle.source 0 ⟨0, by decide⟩) (middle.source 2 ⟨0, by decide⟩)
      (middle.source_ne_of_different_mark (j := 0) (j' := 2) (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩)
      (namedSources_ne_of_different_targets middle last (by decide) 0 1 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (namedSources_ne_of_different_targets middle last (by decide) 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩)
  have hDegree : p.natDegree = 4 := hdeg
  have zeroChart := chartValue_eq_of_map e _ 0 hz
  have oneChart := chartValue_eq_of_map e _ 1 ho
  have distinct_0_0_1 : middle.source 0 ⟨0, by decide⟩ ≠ middle.source 2 ⟨0, by decide⟩ :=
    middle.source_ne_of_different_mark (j := 0) (j' := 2) (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩
  have hZero : p.roots = weightedRoots [(0,3), (1,1)] := by
    have h := roots_eq_chartValues d e p middle.target 0 hd0 hr
      [(middle.source 0 ⟨0, by decide⟩, 3), (middle.source 2 ⟨0, by decide⟩, 1)]
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
          List.not_mem_nil, List.mem_cons, or_false,
          not_false_eq_true, true_and, distinct_0_0_1])
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨middle.source_restrict 0 ⟨0, by decide⟩,
          namedSource_finite middle last (by decide) e 0 1 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          middle.source_localDegree 0 ⟨0, by decide⟩⟩
        · exact ⟨middle.source_restrict 2 ⟨0, by decide⟩,
          namedSource_finite middle last (by decide) e 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          middle.source_localDegree 2 ⟨0, by decide⟩⟩
        ) (by rw [hDegree]; rfl)
    simpa only [List.map_cons, List.map_nil, Prod.fst, Prod.snd, map_zero, sub_zero, zeroChart, oneChart] using h
  have distinct_1_0_1 : first.source 0 ⟨0, by decide⟩ ≠ first.source 1 ⟨0, by decide⟩ :=
    first.source_ne_of_different_mark (j := 0) (j' := 1) (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_1_0_2 : first.source 0 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    first.source_ne_of_different_mark (j := 0) (j' := 1) (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
  have distinct_1_1_2 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (first.source_injective 1 he)
  have hOne : (p-1).roots = weightedRoots [(chartValue e (first.source 0 ⟨0, by decide⟩),2), (chartValue e (first.source 1 ⟨0, by decide⟩),1), (chartValue e (first.source 1 ⟨1, by decide⟩),1)] := by
    have h := roots_eq_chartValues d e p first.target 1 hd1 hr
      [(first.source 0 ⟨0, by decide⟩, 2), (first.source 1 ⟨0, by decide⟩, 1), (first.source 1 ⟨1, by decide⟩, 1)]
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
          List.not_mem_nil, List.mem_cons, or_false,
          not_false_eq_true, true_and, distinct_1_0_1, distinct_1_0_2, distinct_1_1_2])
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨first.source_restrict 0 ⟨0, by decide⟩,
          namedSource_finite first last (by decide) e 0 1 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 0 ⟨0, by decide⟩⟩
        · exact ⟨first.source_restrict 1 ⟨0, by decide⟩,
          namedSource_finite first last (by decide) e 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 1 ⟨0, by decide⟩⟩
        · exact ⟨first.source_restrict 1 ⟨1, by decide⟩,
          namedSource_finite first last (by decide) e 1 1 ⟨1, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 1 ⟨1, by decide⟩⟩
        ) (by rw [hDegree]; rfl)
    simpa only [List.map_cons, List.map_nil, Prod.fst, Prod.snd, map_one] using h
  exact ⟨e,p,hDegree,hZero,hOne,hp,hz,ho⟩

/-- The degree-7 subfield map, with its exact zero and one fibers. -/
theorem actual_roots_index_seven
    (hm : PencilBranchSignature)
    (first : NamedPencilFiber ⟨2,2,3,0⟩) (middle : NamedPencilFiber ⟨3,2,0,1⟩)
    (last : NamedPencilFiber ⟨7,1,0,0⟩) :
    ∃ (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (p : ℂ[X]),
      p.natDegree = 7 ∧ p.roots = weightedRoots [(0,3), (1,3), (chartValue e (middle.source 2 ⟨0, by decide⟩),1)] ∧
      (p-1).roots = weightedRoots [(chartValue e (first.source 0 ⟨0, by decide⟩),2), (chartValue e (first.source 0 ⟨1, by decide⟩),2), (chartValue e (first.source 1 ⟨0, by decide⟩),1), (chartValue e (first.source 1 ⟨1, by decide⟩),1), (chartValue e (first.source 1 ⟨2, by decide⟩),1)] ∧
      (last.source 0 ⟨0, by decide⟩).map e = Place.infty ℂ ∧
      (middle.source 0 ⟨0, by decide⟩).map e = Passport.finitePlace 0 ∧
      (middle.source 0 ⟨1, by decide⟩).map e = Passport.finitePlace 1 := by
  obtain ⟨d,e,p,_,hd0,hd1,hp,hz,ho,hdeg,hr⟩ :=
    polynomial_chart_from_named_fibers first middle last (by decide) (by decide) (by decide)
      hm (by decide) 0 ⟨0, by decide⟩ (middle.source 0 ⟨0, by decide⟩) (middle.source 0 ⟨1, by decide⟩)
      ((fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (middle.source_injective 0 he)))
      (namedSources_ne_of_different_targets middle last (by decide) 0 0 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (namedSources_ne_of_different_targets middle last (by decide) 0 0 ⟨1, by decide⟩ ⟨0, by decide⟩)
  have hDegree : p.natDegree = 7 := hdeg
  have zeroChart := chartValue_eq_of_map e _ 0 hz
  have oneChart := chartValue_eq_of_map e _ 1 ho
  have distinct_0_0_1 : middle.source 0 ⟨0, by decide⟩ ≠ middle.source 0 ⟨1, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (middle.source_injective 0 he)
  have distinct_0_0_2 : middle.source 0 ⟨0, by decide⟩ ≠ middle.source 2 ⟨0, by decide⟩ :=
    middle.source_ne_of_different_mark (j := 0) (j' := 2) (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_0_1_2 : middle.source 0 ⟨1, by decide⟩ ≠ middle.source 2 ⟨0, by decide⟩ :=
    middle.source_ne_of_different_mark (j := 0) (j' := 2) (by decide) ⟨1, by decide⟩ ⟨0, by decide⟩
  have hZero : p.roots = weightedRoots [(0,3), (1,3), (chartValue e (middle.source 2 ⟨0, by decide⟩),1)] := by
    have h := roots_eq_chartValues d e p middle.target 0 hd0 hr
      [(middle.source 0 ⟨0, by decide⟩, 3), (middle.source 0 ⟨1, by decide⟩, 3), (middle.source 2 ⟨0, by decide⟩, 1)]
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
          List.not_mem_nil, List.mem_cons, or_false,
          not_false_eq_true, true_and, distinct_0_0_1, distinct_0_0_2, distinct_0_1_2])
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨middle.source_restrict 0 ⟨0, by decide⟩,
          namedSource_finite middle last (by decide) e 0 0 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          middle.source_localDegree 0 ⟨0, by decide⟩⟩
        · exact ⟨middle.source_restrict 0 ⟨1, by decide⟩,
          namedSource_finite middle last (by decide) e 0 0 ⟨1, by decide⟩ ⟨0, by decide⟩ hp,
          middle.source_localDegree 0 ⟨1, by decide⟩⟩
        · exact ⟨middle.source_restrict 2 ⟨0, by decide⟩,
          namedSource_finite middle last (by decide) e 2 0 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          middle.source_localDegree 2 ⟨0, by decide⟩⟩
        ) (by rw [hDegree]; rfl)
    simpa only [List.map_cons, List.map_nil, Prod.fst, Prod.snd, map_zero, sub_zero, zeroChart, oneChart] using h
  have distinct_1_0_1 : first.source 0 ⟨0, by decide⟩ ≠ first.source 0 ⟨1, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (first.source_injective 0 he)
  have distinct_1_0_2 : first.source 0 ⟨0, by decide⟩ ≠ first.source 1 ⟨0, by decide⟩ :=
    first.source_ne_of_different_mark (j := 0) (j' := 1) (by decide) ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_1_0_3 : first.source 0 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    first.source_ne_of_different_mark (j := 0) (j' := 1) (by decide) ⟨0, by decide⟩ ⟨1, by decide⟩
  have distinct_1_0_4 : first.source 0 ⟨0, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    first.source_ne_of_different_mark (j := 0) (j' := 1) (by decide) ⟨0, by decide⟩ ⟨2, by decide⟩
  have distinct_1_1_2 : first.source 0 ⟨1, by decide⟩ ≠ first.source 1 ⟨0, by decide⟩ :=
    first.source_ne_of_different_mark (j := 0) (j' := 1) (by decide) ⟨1, by decide⟩ ⟨0, by decide⟩
  have distinct_1_1_3 : first.source 0 ⟨1, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    first.source_ne_of_different_mark (j := 0) (j' := 1) (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩
  have distinct_1_1_4 : first.source 0 ⟨1, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    first.source_ne_of_different_mark (j := 0) (j' := 1) (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
  have distinct_1_2_3 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 3) ≠ 1) (first.source_injective 1 he)
  have distinct_1_2_4 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 3) ≠ 2) (first.source_injective 1 he)
  have distinct_1_3_4 : first.source 1 ⟨1, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    fun he ↦ (by decide : (1 : Fin 3) ≠ 2) (first.source_injective 1 he)
  have hOne : (p-1).roots = weightedRoots [(chartValue e (first.source 0 ⟨0, by decide⟩),2), (chartValue e (first.source 0 ⟨1, by decide⟩),2), (chartValue e (first.source 1 ⟨0, by decide⟩),1), (chartValue e (first.source 1 ⟨1, by decide⟩),1), (chartValue e (first.source 1 ⟨2, by decide⟩),1)] := by
    have h := roots_eq_chartValues d e p first.target 1 hd1 hr
      [(first.source 0 ⟨0, by decide⟩, 2), (first.source 0 ⟨1, by decide⟩, 2), (first.source 1 ⟨0, by decide⟩, 1), (first.source 1 ⟨1, by decide⟩, 1), (first.source 1 ⟨2, by decide⟩, 1)]
      (by
        simp only [List.map_cons, List.map_nil, List.nodup_cons, List.nodup_nil,
          List.not_mem_nil, List.mem_cons, or_false,
          not_false_eq_true, true_and, distinct_1_0_1, distinct_1_0_2, distinct_1_0_3, distinct_1_0_4, distinct_1_1_2, distinct_1_1_3, distinct_1_1_4, distinct_1_2_3, distinct_1_2_4, distinct_1_3_4])
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact ⟨first.source_restrict 0 ⟨0, by decide⟩,
          namedSource_finite first last (by decide) e 0 0 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 0 ⟨0, by decide⟩⟩
        · exact ⟨first.source_restrict 0 ⟨1, by decide⟩,
          namedSource_finite first last (by decide) e 0 0 ⟨1, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 0 ⟨1, by decide⟩⟩
        · exact ⟨first.source_restrict 1 ⟨0, by decide⟩,
          namedSource_finite first last (by decide) e 1 0 ⟨0, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 1 ⟨0, by decide⟩⟩
        · exact ⟨first.source_restrict 1 ⟨1, by decide⟩,
          namedSource_finite first last (by decide) e 1 0 ⟨1, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 1 ⟨1, by decide⟩⟩
        · exact ⟨first.source_restrict 1 ⟨2, by decide⟩,
          namedSource_finite first last (by decide) e 1 0 ⟨2, by decide⟩ ⟨0, by decide⟩ hp,
          first.source_localDegree 1 ⟨2, by decide⟩⟩
        ) (by rw [hDegree]; rfl)
    simpa only [List.map_cons, List.map_nil, Prod.fst, Prod.snd, map_one] using h
  exact ⟨e,p,hDegree,hZero,hOne,hp,hz,ho⟩

/-- An index-2 actual overgroup yields its normalized marked polynomial. -/
theorem actual_normalized_index_two
    (hm : PencilBranchSignature)
    (first : NamedPencilFiber ⟨2,0,2,0⟩) (middle : NamedPencilFiber ⟨4,0,1,0⟩)
    (last : NamedPencilFiber ⟨6,0,0,1⟩) :
    ∃ (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (p : ℂ[X]) (l : List (Option ℂ)),
      Passport.PolynomialPassport p 2 l ∧
        ∀ Q : Place ℂ basePencilField, 1 < Q.ramificationIdxIn BaseField → markedValue e Q ∈ l := by
  obtain ⟨e,p,_,hZero,hOne,hp,hz,ho⟩ := actual_roots_index_two hm first middle last
  have distinct_0_1 : last.source 2 ⟨0, by decide⟩ ≠ middle.source 1 ⟨0, by decide⟩ :=
    namedSources_ne_of_different_targets last middle (by decide) 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_0_2 : last.source 2 ⟨0, by decide⟩ ≠ first.source 1 ⟨0, by decide⟩ :=
    namedSources_ne_of_different_targets last first (by decide) 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_0_3 : last.source 2 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    namedSources_ne_of_different_targets last first (by decide) 2 1 ⟨0, by decide⟩ ⟨1, by decide⟩
  have distinct_1_2 : middle.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨0, by decide⟩ :=
    namedSources_ne_of_different_targets middle first (by decide) 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_1_3 : middle.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    namedSources_ne_of_different_targets middle first (by decide) 1 1 ⟨0, by decide⟩ ⟨1, by decide⟩
  have distinct_2_3 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (first.source_injective 1 he)
  have hpoly : Passport.PolynomialPassport p 2 [none, some 0, some 1, some (chartValue e (first.source 1 ⟨1, by decide⟩))] :=
    .two 1 (chartValue e (first.source 1 ⟨1, by decide⟩))
      (by rw [hZero]; simp only [weightedRoots, Multiset.replicate_succ, Multiset.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero])
      (by rw [hOne]; simp only [weightedRoots, Multiset.replicate_succ, Multiset.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero])
  refine ⟨e,p,_,hpoly,?_⟩
  intro Q hQ
  have QB := mem_named_marks hm [last.source 2 ⟨0, by decide⟩, middle.source 1 ⟨0, by decide⟩, first.source 1 ⟨0, by decide⟩, first.source 1 ⟨1, by decide⟩]
    (by simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_false_eq_true, true_and, distinct_0_1, distinct_0_2, distinct_0_3, distinct_1_2, distinct_1_3, distinct_2_3])
    (by rfl)
    (by
      intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · rw [last.source_upperIndex 2 ⟨0, by decide⟩]; decide
      · rw [middle.source_upperIndex 1 ⟨0, by decide⟩]; decide
      · rw [first.source_upperIndex 1 ⟨0, by decide⟩]; decide
      · rw [first.source_upperIndex 1 ⟨1, by decide⟩]; decide
      ) Q hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at QB
  rcases QB with rfl | rfl | rfl | rfl
  · rw [markedValue_of_map_eq_infty e _ hp]
    simp
  · rw [markedValue_of_map_eq_finite e _ 0 hz]
    simp
  · rw [markedValue_of_map_eq_finite e _ 1 ho]
    simp
  · rw [markedValue_of_map_eq_finite e _ _ (chartValue_spec e _ (namedSource_finite first last (by decide) e 1 2 ⟨1, by decide⟩ ⟨0, by decide⟩ hp))]
    simp

/-- An index-3 actual overgroup yields its normalized marked polynomial. -/
theorem actual_normalized_index_three
    (hm : PencilBranchSignature)
    (first : NamedPencilFiber ⟨2,0,3,0⟩) (middle : NamedPencilFiber ⟨3,1,0,0⟩)
    (last : NamedPencilFiber ⟨9,0,0,1⟩) :
    ∃ (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (p : ℂ[X]) (l : List (Option ℂ)),
      Passport.PolynomialPassport p 3 l ∧
        ∀ Q : Place ℂ basePencilField, 1 < Q.ramificationIdxIn BaseField → markedValue e Q ∈ l := by
  obtain ⟨e,p,_,hZero,hOne,hp,_,ho⟩ := actual_roots_index_three hm first middle last
  have distinct_0_1 : last.source 2 ⟨0, by decide⟩ ≠ first.source 1 ⟨0, by decide⟩ :=
    namedSources_ne_of_different_targets last first (by decide) 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_0_2 : last.source 2 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    namedSources_ne_of_different_targets last first (by decide) 2 1 ⟨0, by decide⟩ ⟨1, by decide⟩
  have distinct_0_3 : last.source 2 ⟨0, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    namedSources_ne_of_different_targets last first (by decide) 2 1 ⟨0, by decide⟩ ⟨2, by decide⟩
  have distinct_1_2 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 3) ≠ 1) (first.source_injective 1 he)
  have distinct_1_3 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 3) ≠ 2) (first.source_injective 1 he)
  have distinct_2_3 : first.source 1 ⟨1, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    fun he ↦ (by decide : (1 : Fin 3) ≠ 2) (first.source_injective 1 he)
  have hpoly : Passport.PolynomialPassport p 3 [none, some 1, some (chartValue e (first.source 1 ⟨1, by decide⟩)), some (chartValue e (first.source 1 ⟨2, by decide⟩))] :=
    .three 1 (chartValue e (first.source 1 ⟨1, by decide⟩)) (chartValue e (first.source 1 ⟨2, by decide⟩))
      (by rw [hZero]; simp only [weightedRoots, Multiset.replicate_succ, Multiset.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero])
      (by rw [hOne]; simp only [weightedRoots, Multiset.replicate_succ, Multiset.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero])
  refine ⟨e,p,_,hpoly,?_⟩
  intro Q hQ
  have QB := mem_named_marks hm [last.source 2 ⟨0, by decide⟩, first.source 1 ⟨0, by decide⟩, first.source 1 ⟨1, by decide⟩, first.source 1 ⟨2, by decide⟩]
    (by simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_false_eq_true, true_and, distinct_0_1, distinct_0_2, distinct_0_3, distinct_1_2, distinct_1_3, distinct_2_3])
    (by rfl)
    (by
      intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · rw [last.source_upperIndex 2 ⟨0, by decide⟩]; decide
      · rw [first.source_upperIndex 1 ⟨0, by decide⟩]; decide
      · rw [first.source_upperIndex 1 ⟨1, by decide⟩]; decide
      · rw [first.source_upperIndex 1 ⟨2, by decide⟩]; decide
      ) Q hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at QB
  rcases QB with rfl | rfl | rfl | rfl
  · rw [markedValue_of_map_eq_infty e _ hp]
    simp
  · rw [markedValue_of_map_eq_finite e _ 1 ho]
    simp
  · rw [markedValue_of_map_eq_finite e _ _ (chartValue_spec e _ (namedSource_finite first last (by decide) e 1 2 ⟨1, by decide⟩ ⟨0, by decide⟩ hp))]
    simp
  · rw [markedValue_of_map_eq_finite e _ _ (chartValue_spec e _ (namedSource_finite first last (by decide) e 1 2 ⟨2, by decide⟩ ⟨0, by decide⟩ hp))]
    simp

/-- An index-4 actual overgroup yields its normalized marked polynomial. -/
theorem actual_normalized_index_four
    (hm : PencilBranchSignature)
    (first : NamedPencilFiber ⟨2,1,2,0⟩) (middle : NamedPencilFiber ⟨3,1,0,1⟩)
    (last : NamedPencilFiber ⟨8,0,1,0⟩) :
    ∃ (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (p : ℂ[X]) (l : List (Option ℂ)),
      Passport.PolynomialPassport p 4 l ∧
        ∀ Q : Place ℂ basePencilField, 1 < Q.ramificationIdxIn BaseField → markedValue e Q ∈ l := by
  obtain ⟨e,p,_,hZero,hOne,hp,_,ho⟩ := actual_roots_index_four hm first middle last
  have distinct_0_1 : last.source 1 ⟨0, by decide⟩ ≠ middle.source 2 ⟨0, by decide⟩ :=
    namedSources_ne_of_different_targets last middle (by decide) 1 2 ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_0_2 : last.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨0, by decide⟩ :=
    namedSources_ne_of_different_targets last first (by decide) 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_0_3 : last.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    namedSources_ne_of_different_targets last first (by decide) 1 1 ⟨0, by decide⟩ ⟨1, by decide⟩
  have distinct_1_2 : middle.source 2 ⟨0, by decide⟩ ≠ first.source 1 ⟨0, by decide⟩ :=
    namedSources_ne_of_different_targets middle first (by decide) 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_1_3 : middle.source 2 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    namedSources_ne_of_different_targets middle first (by decide) 2 1 ⟨0, by decide⟩ ⟨1, by decide⟩
  have distinct_2_3 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (first.source_injective 1 he)
  have hpoly : Passport.PolynomialPassport p 4 [none, some 1, some (chartValue e (first.source 1 ⟨0, by decide⟩)), some (chartValue e (first.source 1 ⟨1, by decide⟩))] :=
    .four (chartValue e (first.source 0 ⟨0, by decide⟩)) (chartValue e (first.source 1 ⟨0, by decide⟩)) (chartValue e (first.source 1 ⟨1, by decide⟩))
      (by rw [hZero]; simp only [weightedRoots, Multiset.replicate_succ, Multiset.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero]; ac_rfl)
      (by rw [hOne]; simp only [weightedRoots, Multiset.replicate_succ, Multiset.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero]; ac_rfl)
  refine ⟨e,p,_,hpoly,?_⟩
  intro Q hQ
  have QB := mem_named_marks hm [last.source 1 ⟨0, by decide⟩, middle.source 2 ⟨0, by decide⟩, first.source 1 ⟨0, by decide⟩, first.source 1 ⟨1, by decide⟩]
    (by simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_false_eq_true, true_and, distinct_0_1, distinct_0_2, distinct_0_3, distinct_1_2, distinct_1_3, distinct_2_3])
    (by rfl)
    (by
      intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · rw [last.source_upperIndex 1 ⟨0, by decide⟩]; decide
      · rw [middle.source_upperIndex 2 ⟨0, by decide⟩]; decide
      · rw [first.source_upperIndex 1 ⟨0, by decide⟩]; decide
      · rw [first.source_upperIndex 1 ⟨1, by decide⟩]; decide
      ) Q hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at QB
  rcases QB with rfl | rfl | rfl | rfl
  · rw [markedValue_of_map_eq_infty e _ hp]
    simp
  · rw [markedValue_of_map_eq_finite e _ 1 ho]
    simp
  · rw [markedValue_of_map_eq_finite e _ _ (chartValue_spec e _ (namedSource_finite first last (by decide) e 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩ hp))]
    simp
  · rw [markedValue_of_map_eq_finite e _ _ (chartValue_spec e _ (namedSource_finite first last (by decide) e 1 1 ⟨1, by decide⟩ ⟨0, by decide⟩ hp))]
    simp

/-- An index-7 actual overgroup yields its normalized marked polynomial. -/
theorem actual_normalized_index_seven
    (hm : PencilBranchSignature)
    (first : NamedPencilFiber ⟨2,2,3,0⟩) (middle : NamedPencilFiber ⟨3,2,0,1⟩)
    (last : NamedPencilFiber ⟨7,1,0,0⟩) :
    ∃ (e : basePencilField ≃ₐ[ℂ] RatFunc ℂ) (p : ℂ[X]) (l : List (Option ℂ)),
      Passport.PolynomialPassport p 7 l ∧
        ∀ Q : Place ℂ basePencilField, 1 < Q.ramificationIdxIn BaseField → markedValue e Q ∈ l := by
  obtain ⟨e,p,_,hZero,hOne,hp,_,_⟩ := actual_roots_index_seven hm first middle last
  have hrs : (chartValue e (first.source 0 ⟨0, by decide⟩)) ≠ (chartValue e (first.source 0 ⟨1, by decide⟩)) := by
    apply chartValue_ne_of_place_ne
    · exact fun he ↦ (by decide : (0 : Fin 2) ≠ 1) (first.source_injective 0 he)
    · exact namedSource_finite first last (by decide) e 0 0 ⟨0, by decide⟩ ⟨0, by decide⟩ hp
    · exact namedSource_finite first last (by decide) e 0 0 ⟨1, by decide⟩ ⟨0, by decide⟩ hp
  have distinct_0_1 : middle.source 2 ⟨0, by decide⟩ ≠ first.source 1 ⟨0, by decide⟩ :=
    namedSources_ne_of_different_targets middle first (by decide) 2 1 ⟨0, by decide⟩ ⟨0, by decide⟩
  have distinct_0_2 : middle.source 2 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    namedSources_ne_of_different_targets middle first (by decide) 2 1 ⟨0, by decide⟩ ⟨1, by decide⟩
  have distinct_0_3 : middle.source 2 ⟨0, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    namedSources_ne_of_different_targets middle first (by decide) 2 1 ⟨0, by decide⟩ ⟨2, by decide⟩
  have distinct_1_2 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨1, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 3) ≠ 1) (first.source_injective 1 he)
  have distinct_1_3 : first.source 1 ⟨0, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    fun he ↦ (by decide : (0 : Fin 3) ≠ 2) (first.source_injective 1 he)
  have distinct_2_3 : first.source 1 ⟨1, by decide⟩ ≠ first.source 1 ⟨2, by decide⟩ :=
    fun he ↦ (by decide : (1 : Fin 3) ≠ 2) (first.source_injective 1 he)
  have hpoly : Passport.PolynomialPassport p 7 [some (chartValue e (middle.source 2 ⟨0, by decide⟩)), some (chartValue e (first.source 1 ⟨0, by decide⟩)), some (chartValue e (first.source 1 ⟨1, by decide⟩)), some (chartValue e (first.source 1 ⟨2, by decide⟩))] :=
    .seven (chartValue e (middle.source 2 ⟨0, by decide⟩)) (chartValue e (first.source 0 ⟨0, by decide⟩)) (chartValue e (first.source 0 ⟨1, by decide⟩)) (chartValue e (first.source 1 ⟨0, by decide⟩)) (chartValue e (first.source 1 ⟨1, by decide⟩)) (chartValue e (first.source 1 ⟨2, by decide⟩)) hrs
      (by rw [hZero]; simp only [weightedRoots, Multiset.replicate_succ, Multiset.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero]; ac_rfl)
      (by rw [hOne]; simp only [weightedRoots, Multiset.replicate_succ, Multiset.replicate_zero,
        Multiset.insert_eq_cons, ← Multiset.singleton_add, add_zero]; ac_rfl)
  refine ⟨e,p,_,hpoly,?_⟩
  intro Q hQ
  have QB := mem_named_marks hm [middle.source 2 ⟨0, by decide⟩, first.source 1 ⟨0, by decide⟩, first.source 1 ⟨1, by decide⟩, first.source 1 ⟨2, by decide⟩]
    (by simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_false_eq_true, true_and, distinct_0_1, distinct_0_2, distinct_0_3, distinct_1_2, distinct_1_3, distinct_2_3])
    (by rfl)
    (by
      intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl
      · rw [middle.source_upperIndex 2 ⟨0, by decide⟩]; decide
      · rw [first.source_upperIndex 1 ⟨0, by decide⟩]; decide
      · rw [first.source_upperIndex 1 ⟨1, by decide⟩]; decide
      · rw [first.source_upperIndex 1 ⟨2, by decide⟩]; decide
      ) Q hQ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at QB
  rcases QB with rfl | rfl | rfl | rfl
  · rw [markedValue_of_map_eq_finite e _ _ (chartValue_spec e _ (namedSource_finite middle last (by decide) e 2 0 ⟨0, by decide⟩ ⟨0, by decide⟩ hp))]
    simp
  · rw [markedValue_of_map_eq_finite e _ _ (chartValue_spec e _ (namedSource_finite first last (by decide) e 1 0 ⟨0, by decide⟩ ⟨0, by decide⟩ hp))]
    simp
  · rw [markedValue_of_map_eq_finite e _ _ (chartValue_spec e _ (namedSource_finite first last (by decide) e 1 0 ⟨1, by decide⟩ ⟨0, by decide⟩ hp))]
    simp
  · rw [markedValue_of_map_eq_finite e _ _ (chartValue_spec e _ (namedSource_finite first last (by decide) e 1 0 ⟨2, by decide⟩ ⟨0, by decide⟩ hp))]
    simp

end
end Paper60.Level63.Base
