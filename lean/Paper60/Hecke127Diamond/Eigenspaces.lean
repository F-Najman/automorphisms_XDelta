import Paper60.Hecke127Diamond.Operator

/-! # The two eigenspaces of the diamond and the Hecke operator on them

The diamond `D` has a five-dimensional `+1` eigenspace and a four-dimensional `−1` eigenspace on
the nine-dimensional cusp space. The Hecke operator `T` at 127 commutes with `D`, so it preserves
both. Its restrictions have characteristic polynomials X³(X − 8)² and (X + 16)⁴.

The proof uses nine integral common eigenvectors. They are the columns of `eigenMatrix`, the
same matrix as the private eigenvector matrix of `Level63HeckeAt127Matrix`, and are rechecked
here by the kernel for both integral matrices. -/

namespace Paper60.Level63.Hecke127Diamond

open HeckeAt127 CanonicalOrbit Matrix Polynomial Module

noncomputable section

/-- Integral common eigenvectors of `heckeMatrix` and `diamondIntegral`, as columns. -/
def eigenMatrix : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![0,1,0,-1,0,0,-1,-1,0],
  ![0,0,-1,0,1,1,0,0,0],
  ![1,0,0,0,0,0,0,0,0],
  ![0,-1,0,-1,0,0,2,0,0],
  ![0,0,-2,0,-2,0,0,0,0],
  ![0,-1,0,-1,0,0,0,2,0],
  ![0,0,3,0,-1,0,0,0,-1],
  ![0,2,0,6,0,0,0,0,0],
  ![0,0,1,0,1,0,0,0,1]]

/-- Four times the inverse of `eigenMatrix`. -/
def eigenInverse : Matrix (Fin 9) (Fin 9) ℤ := ![
  ![0,0,4,0,0,0,0,0,0],
  ![6,0,0,3,0,3,0,2,0],
  ![0,0,0,0,0,0,1,0,1],
  ![-2,0,0,-1,0,-1,0,0,0],
  ![0,0,0,0,-2,0,-1,0,-1],
  ![0,4,0,0,2,0,2,0,2],
  ![2,0,0,3,0,1,0,1,0],
  ![2,0,0,1,0,3,0,1,0],
  ![0,0,0,0,2,0,0,0,4]]

/-- The eigenvalues of `T` on the columns of `eigenMatrix`. -/
def heckeEigenvalue : Fin 9 → ℤ := ![0, 0, 0, 8, 8, -16, -16, -16, -16]

/-- The eigenvalues of `D` on the columns of `eigenMatrix`. -/
def diamondEigenvalue : Fin 9 → ℤ := ![1, 1, 1, 1, 1, -1, -1, -1, -1]

theorem heckeMatrix_mul_eigenMatrix :
    heckeMatrix * eigenMatrix = eigenMatrix * diagonal heckeEigenvalue := by
  have h : ∀ i j, (heckeMatrix * eigenMatrix) i j = (eigenMatrix * diagonal heckeEigenvalue) i j := by
    decide +kernel
  exact Matrix.ext h

theorem diamondIntegral_mul_eigenMatrix :
    diamondIntegral * eigenMatrix = eigenMatrix * diagonal diamondEigenvalue := by
  have h : ∀ i j,
      (diamondIntegral * eigenMatrix) i j = (eigenMatrix * diagonal diamondEigenvalue) i j := by
    decide +kernel
  exact Matrix.ext h

theorem eigenMatrix_mul_eigenInverse :
    eigenMatrix * eigenInverse = diagonal (fun _ ↦ (4 : ℤ)) := by
  have h : ∀ i j : Fin 9, (eigenMatrix * eigenInverse) i j = if i = j then 4 else 0 := by
    decide +kernel
  exact Matrix.ext fun i j ↦ by simpa [diagonal_apply] using h i j

/-- The complex eigenvector matrix. -/
abbrev P : Matrix (Fin 9) (Fin 9) ℂ := eigenMatrix.map (Int.castRingHom ℂ)

/-- Its inverse. -/
abbrev Q : Matrix (Fin 9) (Fin 9) ℂ := (4 : ℂ)⁻¹ • eigenInverse.map (Int.castRingHom ℂ)

private theorem cast_mul (A B : Matrix (Fin 9) (Fin 9) ℤ) :
    (A * B).map (Int.castRingHom ℂ) = A.map (Int.castRingHom ℂ) * B.map (Int.castRingHom ℂ) :=
  map_mul (Int.castRingHom ℂ).mapMatrix A B

theorem P_mul_Q : P * Q = 1 := by
  rw [Q, Matrix.mul_smul, ← cast_mul, eigenMatrix_mul_eigenInverse, diagonal_map (map_zero _),
    ← smul_one_eq_diagonal]
  rw [smul_smul]
  norm_num

theorem Q_mul_P : Q * P = 1 := mul_eq_one_comm.mp P_mul_Q

/-- The common eigenbasis of `T` and `D`. -/
def eigenBasis : Module.Basis (Fin 9) ℂ S :=
  cuspBasis.map (Matrix.toLinOfInv cuspBasis cuspBasis P_mul_Q Q_mul_P)

theorem eigenBasis_apply (j : Fin 9) :
    eigenBasis j = Matrix.toLin cuspBasis cuspBasis P (cuspBasis j) := rfl

theorem eigenBasis_eq_sum (j : Fin 9) :
    eigenBasis j = ∑ i, (eigenMatrix i j : ℂ) • cuspBasis i := by
  rw [eigenBasis_apply, Matrix.toLin_self]
  rfl

private theorem apply_eigenBasis {f : Module.End ℂ S} {M : Matrix (Fin 9) (Fin 9) ℤ}
    (hf : LinearMap.toMatrix cuspBasis cuspBasis f = M.map (Int.castRingHom ℂ))
    {μ : Fin 9 → ℤ} (h : M * eigenMatrix = eigenMatrix * diagonal μ) (j : Fin 9) :
    f (eigenBasis j) = (μ j : ℂ) • eigenBasis j := by
  have hf' : f = Matrix.toLin cuspBasis cuspBasis (M.map (Int.castRingHom ℂ)) := by
    rw [← hf, Matrix.toLin_toMatrix]
  have hc : M.map (Int.castRingHom ℂ) * P = P * diagonal (fun i ↦ (μ i : ℂ)) := by
    rw [← cast_mul, h, cast_mul, diagonal_map (map_zero _)]
    rfl
  rw [eigenBasis_apply, hf', ← LinearMap.comp_apply,
    ← Matrix.toLin_mul cuspBasis cuspBasis cuspBasis, hc,
    Matrix.toLin_mul cuspBasis cuspBasis cuspBasis, LinearMap.comp_apply, Matrix.toLin_self]
  simp [diagonal_apply, ite_smul, Finset.sum_ite_eq']

theorem T_eigenBasis (j : Fin 9) : T (eigenBasis j) = (heckeEigenvalue j : ℂ) • eigenBasis j :=
  apply_eigenBasis toMatrix_T_eq heckeMatrix_mul_eigenMatrix j

theorem D_eigenBasis (j : Fin 9) : D (eigenBasis j) = (diamondEigenvalue j : ℂ) • eigenBasis j :=
  apply_eigenBasis toMatrix_D diamondIntegral_mul_eigenMatrix j

/-- `T` commutes with `D`, because `D` is a polynomial in `T`. -/
theorem commute_T_D : Commute T D := by
  have h : Commute T ((24576 : ℂ) • (1 - D)) := by
    rw [hecke_square_diamond]
    exact ((Commute.refl T).pow_right 2).mul_right
      (((Commute.refl T).pow_right 2).sub_right (Commute.ofNat_right T 64))
  have h1 : Commute T (1 - D) := by
    have h' := h.smul_right (24576 : ℂ)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h'
  simpa using (Commute.one_right T).sub_right h1

/-- The `+1` eigenspace of the diamond. -/
abbrev plusSpace : Submodule ℂ S := Module.End.eigenspace D 1

/-- The `−1` eigenspace of the diamond. -/
abbrev minusSpace : Submodule ℂ S := Module.End.eigenspace D (-1)

/-- Indices of the eigenvectors with diamond eigenvalue `+1`. -/
abbrev plusIdx : Fin 5 → Fin 9 := Fin.castAdd 4

/-- Indices of the eigenvectors with diamond eigenvalue `−1`. -/
abbrev minusIdx : Fin 4 → Fin 9 := Fin.natAdd 5

private theorem plus_sign : ∀ i : Fin 5, diamondEigenvalue (plusIdx i) = 1 := by decide
private theorem minus_sign : ∀ i : Fin 4, diamondEigenvalue (minusIdx i) = -1 := by decide

private theorem plus_le :
    Submodule.span ℂ (Set.range (eigenBasis ∘ plusIdx)) ≤ plusSpace := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Function.comp_apply, D_eigenBasis,
    plus_sign]
  simp

private theorem minus_le :
    Submodule.span ℂ (Set.range (eigenBasis ∘ minusIdx)) ≤ minusSpace := by
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Function.comp_apply, D_eigenBasis,
    minus_sign]
  simp

private theorem plus_li : LinearIndependent ℂ (eigenBasis ∘ plusIdx) :=
  eigenBasis.linearIndependent.comp _ (Fin.castAdd_injective 5 4)

private theorem minus_li : LinearIndependent ℂ (eigenBasis ∘ minusIdx) :=
  eigenBasis.linearIndependent.comp _ (Fin.natAdd_injective 4 5)

theorem disjoint_plusSpace_minusSpace : Disjoint plusSpace minusSpace := by
  rw [Submodule.disjoint_def]
  intro f hp hm
  rw [Module.End.mem_eigenspace_iff] at hp hm
  have h2 : (2 : ℂ) • f = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← one_smul ℂ f]
    rw [← hp, hm, neg_one_smul, neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private instance : FiniteDimensional ℂ S := Module.Finite.of_basis cuspBasis

private theorem finrank_S : finrank ℂ S = 9 := by
  rw [Module.finrank_eq_card_basis cuspBasis, Fintype.card_fin]

private theorem finrank_add_le : finrank ℂ plusSpace + finrank ℂ minusSpace ≤ 9 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq plusSpace minusSpace
  rw [disjoint_iff.mp disjoint_plusSpace_minusSpace, finrank_bot, add_zero] at h
  rw [← h, ← finrank_S]
  exact Submodule.finrank_le _

private theorem finrank_plus_span :
    finrank ℂ (Submodule.span ℂ (Set.range (eigenBasis ∘ plusIdx))) = 5 := by
  rw [finrank_span_eq_card plus_li, Fintype.card_fin]

private theorem finrank_minus_span :
    finrank ℂ (Submodule.span ℂ (Set.range (eigenBasis ∘ minusIdx))) = 4 := by
  rw [finrank_span_eq_card minus_li, Fintype.card_fin]

/-- The `+1` eigenspace is spanned by the first five common eigenvectors. -/
theorem plusSpace_eq_span : Submodule.span ℂ (Set.range (eigenBasis ∘ plusIdx)) = plusSpace := by
  refine Submodule.eq_of_le_of_finrank_le plus_le ?_
  have h1 := Submodule.finrank_mono minus_le
  have h2 := finrank_add_le
  rw [finrank_minus_span] at h1
  rw [finrank_plus_span]
  omega

/-- The `−1` eigenspace is spanned by the last four common eigenvectors. -/
theorem minusSpace_eq_span :
    Submodule.span ℂ (Set.range (eigenBasis ∘ minusIdx)) = minusSpace := by
  refine Submodule.eq_of_le_of_finrank_le minus_le ?_
  have h1 := Submodule.finrank_mono plus_le
  have h2 := finrank_add_le
  rw [finrank_plus_span] at h1
  rw [finrank_minus_span]
  omega

theorem finrank_plusSpace : finrank ℂ plusSpace = 5 := by
  rw [← plusSpace_eq_span, finrank_plus_span]

theorem finrank_minusSpace : finrank ℂ minusSpace = 4 := by
  rw [← minusSpace_eq_span, finrank_minus_span]

/-- The cusp space is the direct sum of the two eigenspaces of the diamond. -/
theorem isCompl_plusSpace_minusSpace : IsCompl plusSpace minusSpace := by
  refine ⟨disjoint_plusSpace_minusSpace, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq plusSpace minusSpace
  rw [disjoint_iff.mp disjoint_plusSpace_minusSpace, finrank_bot, add_zero, finrank_plusSpace,
    finrank_minusSpace] at h
  rw [h, finrank_S]

theorem T_mapsTo_plusSpace : ∀ f ∈ plusSpace, T f ∈ plusSpace := by
  intro f hf
  rw [Module.End.mem_eigenspace_iff] at hf ⊢
  have h := LinearMap.congr_fun commute_T_D.eq f
  change T (D f) = D (T f) at h
  rw [← h, hf, map_smul]

theorem T_mapsTo_minusSpace : ∀ f ∈ minusSpace, T f ∈ minusSpace := by
  intro f hf
  rw [Module.End.mem_eigenspace_iff] at hf ⊢
  have h := LinearMap.congr_fun commute_T_D.eq f
  change T (D f) = D (T f) at h
  rw [← h, hf, map_smul]

/-- `T` restricted to the `+1` eigenspace. -/
def Tplus : Module.End ℂ plusSpace := T.restrict T_mapsTo_plusSpace

/-- `T` restricted to the `−1` eigenspace. -/
def Tminus : Module.End ℂ minusSpace := T.restrict T_mapsTo_minusSpace

/-- A basis of the `+1` eigenspace of common eigenvectors. -/
def plusBasis : Module.Basis (Fin 5) ℂ plusSpace :=
  (Module.Basis.span plus_li).map (LinearEquiv.ofEq _ _ plusSpace_eq_span)

/-- A basis of the `−1` eigenspace of common eigenvectors. -/
def minusBasis : Module.Basis (Fin 4) ℂ minusSpace :=
  (Module.Basis.span minus_li).map (LinearEquiv.ofEq _ _ minusSpace_eq_span)

theorem coe_plusBasis (i : Fin 5) : (plusBasis i : S) = eigenBasis (plusIdx i) := by
  simp [plusBasis, Module.Basis.span_apply]

theorem coe_minusBasis (i : Fin 4) : (minusBasis i : S) = eigenBasis (minusIdx i) := by
  simp [minusBasis, Module.Basis.span_apply]

theorem toMatrix_Tplus : LinearMap.toMatrix plusBasis plusBasis Tplus =
    diagonal (fun i ↦ (heckeEigenvalue (plusIdx i) : ℂ)) := by
  have h (j : Fin 5) : Tplus (plusBasis j) = (heckeEigenvalue (plusIdx j) : ℂ) • plusBasis j := by
    apply Subtype.ext
    rw [Tplus, LinearMap.coe_restrict_apply, Submodule.coe_smul, coe_plusBasis, T_eigenBasis]
  ext i j
  rw [LinearMap.toMatrix_apply, h, map_smul, Module.Basis.repr_self, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

theorem toMatrix_Tminus : LinearMap.toMatrix minusBasis minusBasis Tminus =
    diagonal (fun i ↦ (heckeEigenvalue (minusIdx i) : ℂ)) := by
  have h (j : Fin 4) :
      Tminus (minusBasis j) = (heckeEigenvalue (minusIdx j) : ℂ) • minusBasis j := by
    apply Subtype.ext
    rw [Tminus, LinearMap.coe_restrict_apply, Submodule.coe_smul, coe_minusBasis, T_eigenBasis]
  ext i j
  rw [LinearMap.toMatrix_apply, h, map_smul, Module.Basis.repr_self, diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- On the `+1` eigenspace of the diamond, `T` has characteristic polynomial X³(X − 8)². -/
theorem charpoly_Tplus : Tplus.charpoly = X ^ 3 * (X - 8) ^ 2 := by
  have hv : ∀ i : Fin 5, heckeEigenvalue (plusIdx i) = ![0, 0, 0, 8, 8] i := by decide
  rw [← LinearMap.charpoly_toMatrix Tplus plusBasis, toMatrix_Tplus, charpoly_diagonal]
  simp only [hv, Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp [map_ofNat C]
  ring

/-- On the `−1` eigenspace of the diamond, `T` has characteristic polynomial (X + 16)⁴. -/
theorem charpoly_Tminus : Tminus.charpoly = (X + 16) ^ 4 := by
  have hv : ∀ i : Fin 4, heckeEigenvalue (minusIdx i) = -16 := by decide
  rw [← LinearMap.charpoly_toMatrix Tminus minusBasis, toMatrix_Tminus, charpoly_diagonal]
  simp only [hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [map_ofNat C]

end
end Paper60.Level63.Hecke127Diamond
