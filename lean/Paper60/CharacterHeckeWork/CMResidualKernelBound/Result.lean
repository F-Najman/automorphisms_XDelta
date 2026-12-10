import Paper60.CharacterHeckeWork.CMInertKernel.Result

/-! # Stage CMResidualKernelBound (parent C09)

Reusable certificate for bounding the CM part of `S₂(N, 1)` from

* an explicit **discriminant support** hypothesis (`D ∣ N` for every CM-by-`D` index), and
* separate **per-discriminant dimension bounds** `b D`;

plus a computable **rank/nullity acceptance theorem**: integer matrices representing the actual
good Hecke operators `T_q` (Tau Ceti's `heckeTCuspNat`, via `lrEndFamily`) on a basis of the actual
trivial-character space, together with an integer rank certificate `A * M * B = d • 1`, bound the
dimension of the joint kernel, hence of every CM-by-`D` block with all `q` inert. See `HANDOFF.md`.
-/

namespace Paper60.CharacterHeckeWork.CMResidualKernelBound

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2 _root_.CuspForm
open Paper60.CMBridgeWork.DimensionBridge
open scoped MatrixGroups ModularForm

noncomputable section

/-! ## 1. Support: summing the per-discriminant blocks -/

/-- `ncard` of a finite union over a `Finset` is at most the sum of the `ncard`s. -/
theorem ncard_biUnion_le {α : Type*} (s : Finset ℕ) (f : ℕ → Set α) :
    (⋃ D ∈ s, f D).ncard ≤ ∑ D ∈ s, (f D).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- **Explicit support**: if every CM-by-`D` index (`-D` fundamental) has `D ∣ N`, then every CM
index lies in a block indexed by `discSet N`. Any character. -/
theorem cmIndex_subset_biUnion (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (hsupp : ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) → ∀ x ∈ cmIndexBy N χ D, D ∣ N) :
    cmIndex N χ ⊆ ⋃ D ∈ discSet N, cmIndexBy N χ D := by
  rintro x ⟨hind, D, hfund, hcm⟩
  have hx : x ∈ cmIndexBy N χ D := ⟨hind, hcm⟩
  refine Set.mem_biUnion (x := D) ?_ hx
  exact mem_discSet.mpr ⟨⟨hsupp D hfund x hx, NeZero.ne N⟩, hfund⟩

/-- Same support statement at the level of subspaces. -/
theorem cmSubspace_le_biSup (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (hsupp : ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) → ∀ x ∈ cmIndexBy N χ D, D ∣ N) :
    cmSubspace N χ ≤ ⨆ D ∈ discSet N, cmSubspaceBy N χ D := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp (cmIndex_subset_biUnion N χ hsupp hx)
  have h1 : lrForm N 2 x ∈ cmSubspaceBy N χ D := Submodule.subset_span ⟨x, hxD, rfl⟩
  have h2 : lrForm N 2 x ∈ ⨆ (_ : D ∈ discSet N), cmSubspaceBy N χ D :=
    Submodule.mem_iSup_of_mem hD h1
  exact Submodule.mem_iSup_of_mem D h2

/-- `dim S₂(N, χ)^CM ≤ ∑_{D ∈ discSet N} dim S₂(N, χ)^{CM by D}` under the support hypothesis.
Any character. -/
theorem finrank_cmSubspace_le_sum (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (hsupp : ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) → ∀ x ∈ cmIndexBy N χ D, D ∣ N) :
    Module.finrank ℂ (cmSubspace N χ) ≤
      ∑ D ∈ discSet N, Module.finrank ℂ (cmSubspaceBy N χ D) := by
  have h : ∀ D, Module.finrank ℂ (cmSubspaceBy N χ D) = (cmIndexBy N χ D).ncard :=
    fun D ↦ finrank_span_lrForm_image _
  rw [finrank_cmSubspace, Nat.card_coe_set_eq, Finset.sum_congr rfl fun D _ ↦ h D]
  exact (Set.ncard_le_ncard (cmIndex_subset_biUnion N χ hsupp) (Set.toFinite _)).trans
    (ncard_biUnion_le _ _)

/-- General character version of the endpoint. -/
theorem finrank_cmSubspace_le_sum_bound (N : ℕ) [NeZero N] (χ : (ZMod N)ˣ →* ℂˣ)
    (hsupp : ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) → ∀ x ∈ cmIndexBy N χ D, D ∣ N)
    (b : ℕ → ℕ) (hb : ∀ D ∈ discSet N, Module.finrank ℂ (cmSubspaceBy N χ D) ≤ b D) :
    Module.finrank ℂ (cmSubspace N χ) ≤ ∑ D ∈ discSet N, b D :=
  (finrank_cmSubspace_le_sum N χ hsupp).trans (Finset.sum_le_sum hb)

/-! ## 2. Rank / nullity acceptance for matrices of actual operators -/

/-- Vertical stacking of a family of square matrices. -/
def stack {ι R : Type*} {n : ℕ} (M : ι → Matrix (Fin n) (Fin n) R) :
    Matrix (ι × Fin n) (Fin n) R :=
  Matrix.of fun p l ↦ M p.1 p.2 l

/-- **Computable rank certificate**: `d ≠ 0` and `A * M * B = d • 1` over `ℤ`. Decidable; check it
by `decide` (kernel) on concrete data. -/
def RankCert {m n r : Type*} [Fintype m] [Fintype n] [DecidableEq r]
    (M : Matrix m n ℤ) (A : Matrix r m ℤ) (B : Matrix n r ℤ) (d : ℤ) : Prop :=
  d ≠ 0 ∧ A * M * B = d • (1 : Matrix r r ℤ)

instance {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (M : Matrix m n ℤ) (A : Matrix r m ℤ) (B : Matrix n r ℤ) (d : ℤ) :
    Decidable (RankCert M A B d) := by
  unfold RankCert; infer_instance

/-- A rank certificate gives `card r ≤ rank M` over any field of characteristic zero. -/
theorem card_le_rank_of_cert {K : Type*} [Field K] [CharZero K]
    {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {M : Matrix m n ℤ} {A : Matrix r m ℤ} {B : Matrix n r ℤ} {d : ℤ}
    (h : RankCert M A B d) : Fintype.card r ≤ (M.map (Int.cast : ℤ → K)).rank := by
  obtain ⟨hd, hAMB⟩ := h
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  have h1 : A.map (Int.cast : ℤ → K) * M.map (Int.cast : ℤ → K) * B.map (Int.cast : ℤ → K) =
      (d : K) • (1 : Matrix r r K) := by
    have h0 : (A * M * B).map (Int.castRingHom K) = (d • (1 : Matrix r r ℤ)).map
        (Int.castRingHom K) := by rw [hAMB]
    rw [Matrix.map_mul, Matrix.map_mul] at h0
    refine Eq.trans h0 ?_
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  have key : ((d : K)⁻¹ • A.map (Int.cast : ℤ → K)) * M.map (Int.cast : ℤ → K) *
      B.map (Int.cast : ℤ → K) = 1 := by
    rw [Matrix.smul_mul, Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hdK, one_smul]
  calc Fintype.card r = (1 : Matrix r r K).rank := (Matrix.rank_one).symm
    _ = _ := by rw [← key]
    _ ≤ _ := Matrix.rank_mul_le_left _ _
    _ ≤ _ := Matrix.rank_mul_le_right _ _

/-- Rank–nullity for a matrix: `dim ker = n - rank`. -/
theorem finrank_ker_mulVecLin {K : Type*} [Field K] {m : Type*} {n : ℕ}
    (S : Matrix m (Fin n) K) :
    Module.finrank K (LinearMap.ker S.mulVecLin) = n - S.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fin_fun] at h
  omega

/-- **Abstract acceptance theorem.** Let `W ≤ V` have basis `b`, and let `T i : V → V` satisfy
`T i (b l) = ∑ j, M i j l • b j` (so `M i` is the matrix of `T i` on `W`, which is then
`T i`-stable). Then `dim (W ∩ ⋂ ker T i) ≤ dim ker (stack M) = n - rank (stack M)`. -/
theorem finrank_inf_iInf_ker_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] {n : ℕ} (W : Submodule K V) (b : Module.Basis (Fin n) K W)
    (T : ι → V →ₗ[K] V) (M : ι → Matrix (Fin n) (Fin n) K)
    (hM : ∀ i l, T i (b l) = ∑ j, M i j l • (b j : V)) :
    Module.finrank K (W ⊓ ⨅ i, LinearMap.ker (T i) : Submodule K V) ≤
      Module.finrank K (LinearMap.ker (stack M).mulVecLin) := by
  set P : Submodule K V := W ⊓ ⨅ i, LinearMap.ker (T i)
  let φ : P →ₗ[K] (Fin n → K) :=
    b.equivFun.toLinearMap ∘ₗ Submodule.inclusion (inf_le_left : P ≤ W)
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have := b.equivFun.injective hxy
    exact Submodule.inclusion_injective _ this
  have hli : LinearIndependent K (fun j ↦ (b j : V)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hrange : ∀ x : P, φ x ∈ LinearMap.ker (stack M).mulVecLin := by
    intro x
    set c := φ x with hc
    have hx : (x : V) = ∑ l, c l • (b l : V) := by
      have := b.sum_equivFun (Submodule.inclusion (inf_le_left : P ≤ W) x)
      have := congrArg (fun w : W ↦ (w : V)) this
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inclusion] at this
      rw [← this]
      rfl
    have hker : ∀ i, T i x = 0 := fun i ↦
      LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (x.2 : (x : V) ∈ P).2 i)
    rw [LinearMap.mem_ker]
    funext ⟨i, j⟩
    have hTi : ∑ j, Matrix.mulVec (M i) c j • (b j : V) = 0 := by
      calc ∑ j, Matrix.mulVec (M i) c j • (b j : V) = T i x := by
            rw [hx, map_sum]
            simp only [map_smul, hM, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
              Finset.sum_smul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [mul_comm]
        _ = 0 := hker i
    have := (Fintype.linearIndependent_iff.mp hli) _ hTi j
    show Matrix.mulVec (stack M) c (i, j) = 0
    exact this
  let ψ : P →ₗ[K] LinearMap.ker (stack M).mulVecLin := φ.codRestrict _ hrange
  exact LinearMap.finrank_le_finrank_of_injective (f := ψ)
    (fun x y h ↦ hφinj (congrArg Subtype.val h))

/-- **Integer acceptance theorem (abstract).** With integer matrices and a rank certificate,
`dim (W ∩ ⋂ ker T i) ≤ n - card r`. -/
theorem finrank_inf_iInf_ker_le_of_cert {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] {ι : Type*} [Fintype ι] {n : ℕ} (W : Submodule K V)
    (b : Module.Basis (Fin n) K W) (T : ι → V →ₗ[K] V) (M : ι → Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i l, T i (b l) = ∑ j, ((M i j l : ℤ) : K) • (b j : V))
    {r : Type*} [Fintype r] [DecidableEq r] (A : Matrix r (ι × Fin n) ℤ)
    (B : Matrix (Fin n) r ℤ) (d : ℤ) (hcert : RankCert (stack M) A B d) :
    Module.finrank K (W ⊓ ⨅ i, LinearMap.ker (T i) : Submodule K V) ≤ n - Fintype.card r := by
  have h1 := finrank_inf_iInf_ker_le W b T (fun i ↦ (M i).map (Int.cast : ℤ → K)) hM
  have hstack : stack (fun i ↦ (M i).map (Int.cast : ℤ → K)) =
      (stack M).map (Int.cast : ℤ → K) := rfl
  rw [hstack, finrank_ker_mulVecLin] at h1
  have h2 := card_le_rank_of_cert (K := K) hcert
  omega

/-! ## 3. Specialization to the actual Hecke maps on the trivial-character space -/

/-- **Rank/nullity acceptance on the actual space** `S₂(N, 1) = actualSpace N 1`.
`b` is a basis of the actual trivial-character space, `qs` a family of good primes, and
`M i` an integer matrix with `T_{qs i} (b l) = ∑ j M i j l • b j` for the actual operator
`lrEndFamily N 2 (Sum.inr (qs i)) = heckeTCuspNat 2 (qs i)` on `S₂(Γ₁(N))`. A rank certificate
for the stacked matrix bounds the joint kernel. -/
theorem finrank_actualSpace_inf_iInf_ker_le (N : ℕ) [NeZero N] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (actualSpace N 1)) {ι : Type*} [Fintype ι]
    (qs : ι → {q : ℕ // q.Prime ∧ Nat.Coprime q N}) (M : ι → Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i l, lrEndFamily N 2 (Sum.inr (qs i)) (b l) = ∑ j, ((M i j l : ℤ) : ℂ) • (b j :
      CuspForm ((Gamma1 N).map (mapGL ℝ)) 2))
    {r : Type*} [Fintype r] [DecidableEq r] (A : Matrix r (ι × Fin n) ℤ)
    (B : Matrix (Fin n) r ℤ) (d : ℤ) (hcert : RankCert (stack M) A B d) :
    Module.finrank ℂ (actualSpace N 1 ⊓ ⨅ i, LinearMap.ker (lrEndFamily N 2 (Sum.inr (qs i))) :
      Submodule ℂ _) ≤ n - Fintype.card r :=
  finrank_inf_iInf_ker_le_of_cert (actualSpace N 1) b _ M hM A B d hcert

/-- CM-by-`D` forms lie in the actual space and in every inert kernel (from CMInertKernel). -/
theorem cmSubspaceBy_le_actualSpace_inf_iInf_ker (N : ℕ) [NeZero N] (D : ℕ) {ι : Type*}
    (qs : ι → {q : ℕ // q.Prime ∧ Nat.Coprime q N})
    (hinert : ∀ i, kroneckerSym (-(D : ℤ)) (qs i).val = -1) :
    cmSubspaceBy N 1 D ≤
      actualSpace N 1 ⊓ ⨅ i, LinearMap.ker (lrEndFamily N 2 (Sum.inr (qs i))) :=
  le_inf (cmSubspaceBy_le_actualSpace 1 D) (le_iInf fun i ↦
    CMInertKernel.cmSubspaceBy_le_ker N 1 D (qs i).val (qs i).property (hinert i))

/-- **Per-discriminant certificate**: verified Hecke matrices at primes inert in `ℚ(√-D)` with a
rank certificate bound `dim S₂(N,1)^{CM by D} ≤ n - card r`. -/
theorem finrank_cmSubspaceBy_le_of_cert (N : ℕ) [NeZero N] (D : ℕ) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (actualSpace N 1)) {ι : Type*} [Fintype ι]
    (qs : ι → {q : ℕ // q.Prime ∧ Nat.Coprime q N})
    (hinert : ∀ i, kroneckerSym (-(D : ℤ)) (qs i).val = -1)
    (M : ι → Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i l, lrEndFamily N 2 (Sum.inr (qs i)) (b l) = ∑ j, ((M i j l : ℤ) : ℂ) • (b j :
      CuspForm ((Gamma1 N).map (mapGL ℝ)) 2))
    {r : Type*} [Fintype r] [DecidableEq r] (A : Matrix r (ι × Fin n) ℤ)
    (B : Matrix (Fin n) r ℤ) (d : ℤ) (hcert : RankCert (stack M) A B d) :
    Module.finrank ℂ (cmSubspaceBy N 1 D) ≤ n - Fintype.card r :=
  (Submodule.finrank_mono (cmSubspaceBy_le_actualSpace_inf_iInf_ker N D qs hinert)).trans
    (finrank_actualSpace_inf_iInf_ker_le N b qs M hM A B d hcert)

/-- Data of a per-discriminant Hecke kernel certificate on a fixed basis `b` of `S₂(N, 1)`. -/
structure KernelCert (N : ℕ) [NeZero N] {n : ℕ} (b : Module.Basis (Fin n) ℂ (actualSpace N 1))
    (D : ℕ) where
  /-- number of Hecke primes used -/
  k : ℕ
  /-- the primes -/
  qs : Fin k → {q : ℕ // q.Prime ∧ Nat.Coprime q N}
  inert : ∀ i, kroneckerSym (-(D : ℤ)) (qs i).val = -1
  /-- integer matrices of the actual `T_q` on `b` -/
  M : Fin k → Matrix (Fin n) (Fin n) ℤ
  hM : ∀ i l, lrEndFamily N 2 (Sum.inr (qs i)) (b l) = ∑ j, ((M i j l : ℤ) : ℂ) • (b j :
      CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
  /-- certified rank -/
  r : ℕ
  A : Matrix (Fin r) (Fin k × Fin n) ℤ
  B : Matrix (Fin n) (Fin r) ℤ
  d : ℤ
  cert : RankCert (stack M) A B d

theorem KernelCert.finrank_le {N : ℕ} [NeZero N] {n : ℕ}
    {b : Module.Basis (Fin n) ℂ (actualSpace N 1)} {D : ℕ} (c : KernelCert N b D) :
    Module.finrank ℂ (cmSubspaceBy N 1 D) ≤ n - c.r := by
  simpa using finrank_cmSubspaceBy_le_of_cert N D b c.qs c.inert c.M c.hM c.A c.B c.d c.cert

/-- **Assembled reusable certificate**: support + one kernel certificate per `D ∈ discSet N`. -/
theorem finrank_cmSubspace_le_of_certs (N : ℕ) [NeZero N] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (actualSpace N 1))
    (hsupp : ∀ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) → ∀ x ∈ cmIndexBy N 1 D, D ∣ N)
    (c : ∀ D ∈ discSet N, KernelCert N b D) :
    Module.finrank ℂ (cmSubspace N 1) ≤
      ∑ D ∈ discSet N, if h : D ∈ discSet N then n - (c D h).r else 0 :=
  finrank_cmSubspace_le_sum_bound N 1 hsupp _ fun D hD ↦ by
    simpa [hD] using (c D hD).finrank_le

/-! ## 4. Computability pilot of the checker (pure integer arithmetic, no modular forms) -/

/-- Pilot data: two `2 × 2` integer matrices whose stack has rank `2`. -/
def pilotM : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![1, 0; 0, 0], !![0, 0; 0, 2]]

/-- Row selector for the pilot certificate. -/
def pilotA : Matrix (Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun r p ↦ if p = (r, r) then 1 else 0

/-- Column scaling for the pilot certificate. -/
def pilotB : Matrix (Fin 2) (Fin 2) ℤ := !![2, 0; 0, 1]

theorem pilot_cert : RankCert (stack pilotM) pilotA pilotB 2 := by decide

theorem pilot_rank : 2 ≤ ((stack pilotM).map (Int.cast : ℤ → ℂ)).rank := by
  simpa using card_le_rank_of_cert (K := ℂ) pilot_cert

/-! ## 5. Endpoint -/

/-- **Stage endpoint** (exact type from `stages.json`). -/
theorem result :
    ∀ (N : ℕ) [NeZero N],
      (∀ (D : ℕ), Int.IsFundamentalDiscr (-(D : ℤ)) →
        ∀ x ∈ Paper60.CMBridgeWork.DimensionBridge.cmIndexBy N 1 D, D ∣ N) →
      ∀ b : ℕ → ℕ,
        (∀ D ∈ Paper60.CMBridgeWork.DimensionBridge.discSet N,
          Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspaceBy N 1 D) ≤ b D) →
        Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace N 1) ≤
          Finset.sum (Paper60.CMBridgeWork.DimensionBridge.discSet N) b :=
  fun N _ hsupp b hb ↦ finrank_cmSubspace_le_sum_bound N 1 hsupp b hb

end

end Paper60.CharacterHeckeWork.CMResidualKernelBound
