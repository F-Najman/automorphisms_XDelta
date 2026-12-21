import Mathlib

/-! # Lemma 5.2 (`lem:decomp`) of revision `395e542`: cyclic-kernel decomposition of `T_ℓ^n`

See `HANDOFF.md` in this directory for the precise scope. -/

namespace Paper60.IndependentWork.HeckeChainDecomposition

open Finset

section General

/-- Multiplication by `m` as an additive endomorphism. -/
def smulHom (A : Type*) [AddCommGroup A] (m : ℕ) : A →+ A where
  toFun x := m • x
  map_zero' := smul_zero m
  map_add' x y := smul_add m x y

@[simp] lemma smulHom_apply {A : Type*} [AddCommGroup A] (m : ℕ) (x : A) :
    smulHom A m x = m • x := rfl

/-- First isomorphism theorem, counting form, for a subgroup. -/
theorem card_eq_card_map_mul {A B : Type*} [AddGroup A] [AddGroup B] (f : A →+ B)
    (H : AddSubgroup A) :
    Nat.card H = Nat.card (H.map f) * Nat.card ↥(H ⊓ f.ker) := by
  let f' : H →+ B := f.comp H.subtype
  have h1 := AddSubgroup.card_mul_index f'.ker
  rw [AddSubgroup.index_ker] at h1
  have hr : f'.range = H.map f := by
    simp [f', AddMonoidHom.range_comp]
  have hk : Nat.card f'.ker = Nat.card ↥(H ⊓ f.ker) := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.1.1, AddSubgroup.mem_inf.mpr ⟨x.1.2,
            AddMonoidHom.mem_ker.mpr (AddMonoidHom.mem_ker.mp x.2 :)⟩⟩
        invFun := fun x => ⟨⟨x.1, (AddSubgroup.mem_inf.mp x.2).1⟩,
            AddMonoidHom.mem_ker.mpr
              (AddMonoidHom.mem_ker.mp (AddSubgroup.mem_inf.mp x.2).2 :)⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  rw [← h1, hr, hk, mul_comm]

theorem card_ker_mul_card_range {A B : Type*} [AddGroup A] [AddGroup B] (f : A →+ B) :
    Nat.card f.ker * Nat.card f.range = Nat.card A := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

end General

variable (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ)

instance instNeZeroPow : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩

/-- The model `(ℤ/ℓⁿ)²` of the torsion group `E[ℓⁿ]` of an elliptic curve over `ℚ̄`
(or `ℂ`).  Every subgroup of `E` of order dividing `ℓⁿ`, and every chain of such subgroups,
lies in `E[ℓⁿ]`. -/
abbrev G := ZMod (ℓ ^ n) × ZMod (ℓ ^ n)

noncomputable instance instFintypeAddSubgroupG : Fintype (AddSubgroup (G ℓ n)) := by
  classical
  haveI : Finite (AddSubgroup (G ℓ n)) :=
    Finite.of_injective (fun H : AddSubgroup (G ℓ n) => (H : Set (G ℓ n))) SetLike.coe_injective
  exact Fintype.ofFinite _

/-- Multiplication by `m` on `G`. -/
abbrev mulBy (m : ℕ) : G ℓ n →+ G ℓ n := smulHom (G ℓ n) m

/-- `tor j = G[ℓ^j]`, the kernel of multiplication by `ℓ^j` (for `j ≤ n` this is
`E[ℓ^j]`). -/
def tor (j : ℕ) : AddSubgroup (G ℓ n) := (mulBy ℓ n (ℓ ^ j)).ker

lemma mem_tor {j : ℕ} {x : G ℓ n} : x ∈ tor ℓ n j ↔ ℓ ^ j • x = 0 := by
  simp [tor, AddMonoidHom.mem_ker]

omit hℓ in
lemma zmod_pow_n_smul (x : ZMod (ℓ ^ n)) : ℓ ^ n • x = 0 := by
  simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

omit hℓ in
lemma pow_n_smul (x : G ℓ n) : ℓ ^ n • x = 0 := by
  ext
  · exact zmod_pow_n_smul ℓ n x.1
  · exact zmod_pow_n_smul ℓ n x.2

lemma tor_mono {a b : ℕ} (h : a ≤ b) : tor ℓ n a ≤ tor ℓ n b := by
  intro x hx
  rw [mem_tor] at hx ⊢
  rw [show b = (b - a) + a by omega, pow_add, mul_smul, hx, smul_zero]

lemma tor_n : tor ℓ n n = ⊤ := by
  ext x; simp only [mem_tor, pow_n_smul, AddSubgroup.mem_top]

lemma tor_zero : tor ℓ n 0 = ⊥ := by
  ext x; simp [mem_tor]

/-- In the cyclic group `ℤ/ℓⁿ`, the `ℓ^j`-torsion has exactly `ℓ^j` elements, `j ≤ n`. -/
lemma card_ker_zmod {j : ℕ} (hj : j ≤ n) :
    Nat.card (smulHom (ZMod (ℓ ^ n)) (ℓ ^ j)).ker = ℓ ^ j := by
  classical
  have hℓpos : 0 < ℓ := hℓ.out.pos
  have key : ∀ i, Nat.card (smulHom (ZMod (ℓ ^ n)) (ℓ ^ i)).ker ≤ ℓ ^ i := by
    intro i
    have h := IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod (ℓ ^ n)) (n := ℓ ^ i)
      (pow_pos hℓpos i)
    calc Nat.card (smulHom (ZMod (ℓ ^ n)) (ℓ ^ i)).ker
        = Nat.card {a : ZMod (ℓ ^ n) // ℓ ^ i • a = 0} :=
          Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [AddMonoidHom.mem_ker]))
      _ = Fintype.card {a : ZMod (ℓ ^ n) // ℓ ^ i • a = 0} := Nat.card_eq_fintype_card
      _ = #{a : ZMod (ℓ ^ n) | ℓ ^ i • a = 0} := Fintype.card_subtype _
      _ ≤ ℓ ^ i := h
  refine le_antisymm (key j) ?_
  -- lower bound: the image of multiplication by `ℓ^(n-j)` lies in the `ℓ^j`-torsion
  have hrange : (smulHom (ZMod (ℓ ^ n)) (ℓ ^ (n - j))).range ≤
      (smulHom (ZMod (ℓ ^ n)) (ℓ ^ j)).ker := by
    rintro _ ⟨x, rfl⟩
    rw [AddMonoidHom.mem_ker]
    simp only [smulHom_apply, smul_smul, ← pow_add, show j + (n - j) = n by omega]
    exact zmod_pow_n_smul ℓ n x
  have h1 := card_ker_mul_card_range (smulHom (ZMod (ℓ ^ n)) (ℓ ^ (n - j)))
  rw [Nat.card_zmod] at h1
  have h2 := AddSubgroup.card_le_of_le hrange
  have h3 := key (n - j)
  have : ℓ ^ (n - j) * ℓ ^ j ≤ ℓ ^ (n - j) * Nat.card (smulHom (ZMod (ℓ ^ n)) (ℓ ^ j)).ker := by
    calc ℓ ^ (n - j) * ℓ ^ j = ℓ ^ n := by rw [← pow_add, show n - j + j = n by omega]
      _ = _ := h1.symm
      _ ≤ _ := Nat.mul_le_mul h3 h2
  exact Nat.le_of_mul_le_mul_left this (pow_pos hℓpos _)

lemma card_tor {j : ℕ} (hj : j ≤ n) : Nat.card (tor ℓ n j) = ℓ ^ j * ℓ ^ j := by
  classical
  rw [← card_ker_zmod ℓ n hj]
  calc Nat.card (tor ℓ n j)
      = Nat.card {x : ZMod (ℓ ^ n) × ZMod (ℓ ^ n) // ℓ ^ j • x.1 = 0 ∧ ℓ ^ j • x.2 = 0} :=
        Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
          simp [mem_tor, Prod.ext_iff]))
    _ = Nat.card ({a : ZMod (ℓ ^ n) // ℓ ^ j • a = 0} × {a : ZMod (ℓ ^ n) // ℓ ^ j • a = 0}) :=
        Nat.card_congr (Equiv.subtypeProdEquivProd (p := fun a : ZMod (ℓ ^ n) => ℓ ^ j • a = 0)
          (q := fun a : ZMod (ℓ ^ n) => ℓ ^ j • a = 0))
    _ = _ := by
        rw [Nat.card_prod]
        congr 1 <;>
        exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [AddMonoidHom.mem_ker]))

lemma card_G : Nat.card (G ℓ n) = ℓ ^ n * ℓ ^ n := by
  simp

/-- For `k ≤ n`, `ℓ^k G = G[ℓ^(n-k)]`. -/
lemma range_mulBy {k : ℕ} (hk : k ≤ n) : (mulBy ℓ n (ℓ ^ k)).range = tor ℓ n (n - k) := by
  have hle : (mulBy ℓ n (ℓ ^ k)).range ≤ tor ℓ n (n - k) := by
    rintro _ ⟨x, rfl⟩
    rw [mem_tor]
    simp only [smulHom_apply, smul_smul, ← pow_add, show n - k + k = n by omega, pow_n_smul]
  refine AddSubgroup.eq_of_le_of_card_ge hle ?_
  have h1 := card_ker_mul_card_range (mulBy ℓ n (ℓ ^ k))
  have hker : Nat.card (mulBy ℓ n (ℓ ^ k)).ker = ℓ ^ k * ℓ ^ k := card_tor ℓ n hk
  rw [hker, card_G] at h1
  rw [card_tor ℓ n (Nat.sub_le n k)]
  have hpos : 0 < ℓ ^ k * ℓ ^ k := by have := hℓ.out.pos; positivity
  have : ℓ ^ k * ℓ ^ k * (ℓ ^ (n - k) * ℓ ^ (n - k)) = ℓ ^ n * ℓ ^ n := by
    rw [show n = (n - k) + k from (Nat.sub_add_cancel hk).symm, Nat.add_sub_cancel]
    ring
  rw [← this] at h1
  exact le_of_eq (Nat.eq_of_mul_eq_mul_left hpos h1).symm

/-! ### Subgroups not containing `G[ℓ]` are cyclic -/

/-- If `H ≤ G[ℓ^e]` does not contain `G[ℓ]`, then `#H ≤ ℓ^e`. -/
lemma card_le_of_not_tor_one (hn : 1 ≤ n) :
    ∀ (e : ℕ) (H : AddSubgroup (G ℓ n)), H ≤ tor ℓ n e → ¬ tor ℓ n 1 ≤ H →
      Nat.card H ≤ ℓ ^ e
  | 0, H, hle, _ => by
      rw [tor_zero, le_bot_iff] at hle
      subst hle; simp
  | e + 1, H, hle, hnot => by
      have hsplit := card_eq_card_map_mul (mulBy ℓ n (ℓ ^ 1)) H
      have hmap_le : H.map (mulBy ℓ n (ℓ ^ 1)) ≤ tor ℓ n e := by
        rintro _ ⟨x, hx, rfl⟩
        have := mem_tor ℓ n |>.mp (hle hx)
        rw [mem_tor, smulHom_apply, smul_smul, ← pow_add]
        exact this
      have hmap_sub : H.map (mulBy ℓ n (ℓ ^ 1)) ≤ H := by
        rintro _ ⟨x, hx, rfl⟩
        exact H.nsmul_mem hx _
      have ih := card_le_of_not_tor_one hn e _ hmap_le (fun h => hnot (h.trans hmap_sub))
      -- the `ℓ`-torsion of `H` is a proper subgroup of `G[ℓ] ≅ (ℤ/ℓ)²`
      have hinf : Nat.card ↥(H ⊓ tor ℓ n 1) ≤ ℓ := by
        have hdvd : Nat.card ↥(H ⊓ tor ℓ n 1) ∣ ℓ ^ 2 := by
          have := AddSubgroup.card_dvd_of_le (inf_le_right : H ⊓ tor ℓ n 1 ≤ tor ℓ n 1)
          rwa [card_tor ℓ n hn, pow_one, ← pow_two] at this
        obtain ⟨i, hi, hci⟩ := (Nat.dvd_prime_pow hℓ.out).mp hdvd
        have hi2 : i ≠ 2 := by
          rintro rfl
          apply hnot
          have : H ⊓ tor ℓ n 1 = tor ℓ n 1 := by
            refine AddSubgroup.eq_of_le_of_card_ge inf_le_right ?_
            rw [hci, card_tor ℓ n hn, pow_one, ← pow_two]
          rw [← this]; exact inf_le_left
        rw [hci]
        calc ℓ ^ i ≤ ℓ ^ 1 := Nat.pow_le_pow_right hℓ.out.pos (by omega)
          _ = ℓ := pow_one ℓ
      have : Nat.card ↥(H ⊓ (mulBy ℓ n (ℓ ^ 1)).ker) = Nat.card ↥(H ⊓ tor ℓ n 1) := rfl
      rw [hsplit, this, pow_succ]
      exact Nat.mul_le_mul ih hinf

/-- A subgroup of `G` not containing `G[ℓ]` is cyclic, generated by an element whose order is
its cardinality. -/
lemma exists_generator (hn : 1 ≤ n) (H : AddSubgroup (G ℓ n)) (hnot : ¬ tor ℓ n 1 ≤ H) :
    ∃ c, H = AddSubgroup.zmultiples c ∧ addOrderOf c = Nat.card H := by
  classical
  have hex : ∃ e, H ≤ tor ℓ n e := ⟨n, by rw [tor_n]; exact le_top⟩
  set e := Nat.find hex with he
  have hHe : H ≤ tor ℓ n e := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · refine ⟨0, ?_, ?_⟩
    · rw [h0, tor_zero, le_bot_iff] at hHe
      rw [hHe]; simp
    · rw [h0, tor_zero, le_bot_iff] at hHe
      subst hHe; simp
  · have hs : e = e - 1 + 1 := by omega
    have hmin : ¬ H ≤ tor ℓ n (e - 1) := Nat.find_min hex (by omega)
    obtain ⟨c, hcH, hc⟩ := Set.not_subset.mp hmin
    have hc' : ¬ ℓ ^ (e - 1) • c = 0 := fun h => hc ((mem_tor ℓ n).mpr h)
    have hce : ℓ ^ (e - 1 + 1) • c = 0 := by
      rw [← hs]; exact (mem_tor ℓ n).mp (hHe hcH)
    have hord : addOrderOf c = ℓ ^ (e - 1 + 1) := addOrderOf_eq_prime_pow hc' hce
    have hle : AddSubgroup.zmultiples c ≤ H := AddSubgroup.zmultiples_le_of_mem hcH
    have hcard := card_le_of_not_tor_one ℓ n hn e H hHe hnot
    have heq : AddSubgroup.zmultiples c = H := by
      refine AddSubgroup.eq_of_le_of_card_ge hle ?_
      rw [Nat.card_zmultiples, hord, ← hs]; exact hcard
    refine ⟨c, heq.symm, ?_⟩
    rw [← heq, Nat.card_zmultiples]

/-- A cyclic subgroup does not contain `G[ℓ] ≅ (ℤ/ℓ)²`. -/
lemma not_tor_one_le_zmultiples (hn : 1 ≤ n) (c : G ℓ n) :
    ¬ tor ℓ n 1 ≤ AddSubgroup.zmultiples c := by
  classical
  intro h
  set C := AddSubgroup.zmultiples c
  have hb := IsAddCyclic.card_nsmul_eq_zero_le (α := C) (n := ℓ) hℓ.out.pos
  have hinj : Nat.card (tor ℓ n 1) ≤ Nat.card {a : C // ℓ • a = 0} := by
    refine Nat.card_le_card_of_injective
      (fun x => ⟨⟨x.1, h x.2⟩, Subtype.ext ?_⟩) ?_
    · have := (mem_tor ℓ n).mp x.2
      simpa using this
    · intro x y hxy
      apply Subtype.ext
      have := congrArg (fun z : {a : C // ℓ • a = 0} => (z.1 : G ℓ n)) hxy
      simpa using this
  rw [Nat.card_eq_fintype_card (α := {a : C // ℓ • a = 0}), Fintype.card_subtype,
    card_tor ℓ n hn, pow_one] at hinj
  have h2 := hℓ.out.two_le
  have : ℓ * ℓ ≤ ℓ := hinj.trans hb
  nlinarith

/-! ### Transitivity of `Aut(G) = GL₂(ℤ/ℓⁿ)` on cyclic subgroups of a given order -/

/-- The standard generator `e₁ = (1, 0)` of order `ℓⁿ`. -/
def e1 : G ℓ n := (1, 0)

lemma eq_mul_of_not_isUnit (hn : 1 ≤ n) (x : ZMod (ℓ ^ n)) (hx : ¬ IsUnit x) :
    ∃ t : ZMod (ℓ ^ n), x = (ℓ : ZMod (ℓ ^ n)) * t := by
  have hx' : ¬ x.val.Coprime (ℓ ^ n) := by
    intro h; apply hx
    rw [← ZMod.natCast_zmod_val x]; exact (ZMod.isUnit_iff_coprime _ _).mpr h
  have hdvd : ℓ ∣ x.val := by
    by_contra hnd
    exact hx' (Nat.Coprime.pow_right n ((Nat.coprime_comm).mp
      ((Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr hnd)))
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨(t : ZMod (ℓ ^ n)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, ht, Nat.cast_mul]

/-- Every element of order `ℓ^j` is the image of `ℓ^(n-j) e₁` under an automorphism of `G`. -/
lemma exists_addEquiv (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ n) (c : G ℓ n)
    (hc : addOrderOf c = ℓ ^ j) :
    ∃ g : G ℓ n ≃+ G ℓ n, g (ℓ ^ (n - j) • e1 ℓ n) = c := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · refine ⟨AddEquiv.refl _, ?_⟩
    rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hc
    rw [hc, Nat.sub_zero, AddEquiv.refl_apply, pow_n_smul]
  have hcj : c ∈ (mulBy ℓ n (ℓ ^ (n - j))).range := by
    rw [range_mulBy ℓ n (Nat.sub_le n j), show n - (n - j) = j by omega, mem_tor, ← hc]
    exact addOrderOf_nsmul_eq_zero c
  obtain ⟨⟨a, b⟩, rfl⟩ := hcj
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    refine ⟨{ toFun := fun p => ((u : ZMod (ℓ ^ n)) * p.1, b * p.1 + p.2)
              invFun := fun p => (((u⁻¹ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) * p.1,
                p.2 - b * (((u⁻¹ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) * p.1))
              left_inv := fun p => Prod.ext (by simp) (by simp)
              right_inv := fun p => Prod.ext (by simp) (by simp)
              map_add' := fun p q => Prod.ext (by simp [mul_add]) (by simp; ring) }, ?_⟩
    exact Prod.ext (by simp [e1, nsmul_eq_mul, mul_comm]) (by simp [e1, nsmul_eq_mul, mul_comm])
  by_cases hb : IsUnit b
  · obtain ⟨v, rfl⟩ := hb
    refine ⟨{ toFun := fun p => (a * p.1 + p.2, (v : ZMod (ℓ ^ n)) * p.1)
              invFun := fun p => (((v⁻¹ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) * p.2,
                p.1 - a * (((v⁻¹ : (ZMod (ℓ ^ n))ˣ) : ZMod (ℓ ^ n)) * p.2))
              left_inv := fun p => Prod.ext (by simp) (by simp)
              right_inv := fun p => Prod.ext (by simp) (by simp)
              map_add' := fun p q => Prod.ext (by simp; ring) (by simp [mul_add]) }, ?_⟩
    exact Prod.ext (by simp [e1, nsmul_eq_mul, mul_comm]) (by simp [e1, nsmul_eq_mul, mul_comm])
  exfalso
  obtain ⟨t₁, rfl⟩ := eq_mul_of_not_isUnit ℓ n hn a ha
  obtain ⟨t₂, rfl⟩ := eq_mul_of_not_isUnit ℓ n hn b hb
  have hyl : ((ℓ : ZMod (ℓ ^ n)) * t₁, (ℓ : ZMod (ℓ ^ n)) * t₂) = ℓ • (t₁, t₂) := by
    ext <;> simp [nsmul_eq_mul]
  have hzero : ℓ ^ (j - 1) • (mulBy ℓ n (ℓ ^ (n - j))) ((ℓ : ZMod (ℓ ^ n)) * t₁,
      (ℓ : ZMod (ℓ ^ n)) * t₂) = 0 := by
    rw [hyl, smulHom_apply, smul_smul, smul_smul, ← pow_add, ← pow_succ,
      show (j - 1 + (n - j) + 1) = n by omega]
    exact pow_n_smul ℓ n _
  have := addOrderOf_dvd_of_nsmul_eq_zero hzero
  rw [hc] at this
  have := Nat.le_of_dvd (by have := hℓ.out.pos; positivity) this
  have := (Nat.pow_le_pow_iff_right hℓ.out.one_lt).mp this
  omega

/-! ### Chains of subgroups with successive quotients of order `ℓ` -/

open Classical in
/-- `chainCount j K` is the number of chains `0 = K₀ ⊂ K₁ ⊂ ⋯ ⊂ K_j = K` of subgroups of
`G` with `[K_i : K_{i-1}] = ℓ`. -/
noncomputable def chainCount : ℕ → AddSubgroup (G ℓ n) → ℕ
  | 0, K => if K = ⊥ then 1 else 0
  | j + 1, K => ∑ K' : AddSubgroup (G ℓ n),
      if K' ≤ K ∧ Nat.card K = ℓ * Nat.card K' then chainCount j K' else 0

open Classical in
lemma chainCount_succ (j : ℕ) (K : AddSubgroup (G ℓ n)) :
    chainCount ℓ n (j + 1) K = ∑ K' : AddSubgroup (G ℓ n),
      if K' ≤ K ∧ Nat.card K = ℓ * Nat.card K' then chainCount ℓ n j K' else 0 := rfl

lemma card_of_chainCount_ne_zero :
    ∀ (j : ℕ) (K : AddSubgroup (G ℓ n)), chainCount ℓ n j K ≠ 0 → Nat.card K = ℓ ^ j
  | 0, K, h => by
      have : K = ⊥ := by by_contra hK; simp [chainCount, hK] at h
      subst this; simp
  | j + 1, K, h => by
      rw [chainCount_succ] at h
      obtain ⟨K', _, hK'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      split_ifs at hK' with hc
      · rw [hc.2, card_of_chainCount_ne_zero j K' hK', pow_succ, mul_comm]
      · exact absurd rfl hK'

/-- Automorphisms of `G` act on subgroups. -/
def subgroupEquiv (g : G ℓ n ≃+ G ℓ n) : AddSubgroup (G ℓ n) ≃ AddSubgroup (G ℓ n) where
  toFun H := H.map g.toAddMonoidHom
  invFun H := H.map g.symm.toAddMonoidHom
  left_inv H := by
    ext x; rw [AddSubgroup.mem_map_equiv, AddSubgroup.mem_map_equiv]; simp
  right_inv H := by
    ext x; rw [AddSubgroup.mem_map_equiv, AddSubgroup.mem_map_equiv]; simp

open Classical in
/-- The number of chains ending in `K` only depends on `K` up to automorphisms of `G`. -/
lemma chainCount_map (g : G ℓ n ≃+ G ℓ n) :
    ∀ (j : ℕ) (K : AddSubgroup (G ℓ n)),
      chainCount ℓ n j (K.map g.toAddMonoidHom) = chainCount ℓ n j K
  | 0, K => by
      simp only [chainCount,
        AddSubgroup.map_eq_bot_iff_of_injective K (f := g.toAddMonoidHom) g.injective]
  | j + 1, K => by
      rw [chainCount_succ, chainCount_succ]
      refine (Fintype.sum_equiv (subgroupEquiv ℓ n g) _ _ (fun K' => ?_)).symm
      change _ = ite (K'.map g.toAddMonoidHom ≤ K.map g.toAddMonoidHom ∧
        Nat.card (K.map g.toAddMonoidHom) = ℓ * Nat.card (K'.map g.toAddMonoidHom))
        (chainCount ℓ n j (K'.map g.toAddMonoidHom)) 0
      rw [AddSubgroup.map_le_map_iff_of_injective g.injective,
        AddSubgroup.card_map_of_injective g.injective,
        AddSubgroup.card_map_of_injective g.injective, chainCount_map g j K']

/-- A cyclic group has exactly one chain: `c_{n,0} = 1`. -/
lemma chainCount_zmultiples (hn : 1 ≤ n) :
    ∀ (j : ℕ) (c : G ℓ n), addOrderOf c = ℓ ^ j →
      chainCount ℓ n j (AddSubgroup.zmultiples c) = 1
  | 0, c, hc => by
      rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hc
      subst hc; simp [chainCount]
  | j + 1, c, hc => by
      rw [chainCount_succ]
      have hdvd : ℓ ∣ addOrderOf c := by
        rw [hc]; exact dvd_pow_self ℓ (Nat.succ_ne_zero j)
      have hℓc : addOrderOf (ℓ • c) = ℓ ^ j := by
        rw [addOrderOf_nsmul_of_dvd hℓ.out.ne_zero hdvd, hc, pow_succ,
          Nat.mul_div_cancel _ hℓ.out.pos]
      set Z := AddSubgroup.zmultiples c
      set D := Z ⊓ tor ℓ n j
      have hDcard : Nat.card D ≤ ℓ ^ j :=
        card_le_of_not_tor_one ℓ n hn j D inf_le_right
          (fun h => not_tor_one_le_zmultiples ℓ n hn c (h.trans inf_le_left))
      have hZcard : Nat.card Z = ℓ ^ (j + 1) := by rw [Nat.card_zmultiples, hc]
      -- any subgroup of `Z` of order `ℓ^j` equals `D`
      have huniq : ∀ K' : AddSubgroup (G ℓ n), K' ≤ Z → Nat.card K' = ℓ ^ j → K' = D := by
        intro K' hK' hcard
        have hle : K' ≤ D := by
          refine le_inf hK' (fun x hx => ?_)
          rw [mem_tor, ← hcard]
          have := card_nsmul_eq_zero' (G := K') (x := ⟨x, hx⟩)
          exact congrArg Subtype.val this
        exact AddSubgroup.eq_of_le_of_card_ge hle (hcard ▸ hDcard)
      have hℓcZ : AddSubgroup.zmultiples (ℓ • c) ≤ Z :=
        AddSubgroup.zmultiples_le_of_mem (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples c) _)
      have hℓcard : Nat.card (AddSubgroup.zmultiples (ℓ • c)) = ℓ ^ j := by
        rw [Nat.card_zmultiples, hℓc]
      rw [Finset.sum_eq_single (AddSubgroup.zmultiples (ℓ • c))]
      · rw [if_pos ⟨hℓcZ, by rw [hZcard, hℓcard, pow_succ, mul_comm]⟩]
        exact chainCount_zmultiples hn j (ℓ • c) hℓc
      · intro K' _ hne
        split_ifs with hcond
        · by_contra h0
          have hcK' := card_of_chainCount_ne_zero ℓ n j K' h0
          exact hne ((huniq K' hcond.1 hcK').trans (huniq _ hℓcZ hℓcard).symm)
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h

/-! ### The bijection `K ↦ (k, ℓ^k K)` -/

/-- `lift k C = {x | ℓ^k x ∈ C}`, the preimage of `C` under multiplication by `ℓ^k`.  For a
cyclic `C` of order `ℓ^(n-2k)` it is the subgroup `K ⊇ E[ℓ^k]` of order `ℓⁿ` with
`ℓ^k K = C`. -/
def lift (k : ℕ) (C : AddSubgroup (G ℓ n)) : AddSubgroup (G ℓ n) :=
  C.comap (mulBy ℓ n (ℓ ^ k))

/-- The standard cyclic subgroup of order `ℓ^j`. -/
def stdCyc (j : ℕ) : AddSubgroup (G ℓ n) := AddSubgroup.zmultiples (ℓ ^ (n - j) • e1 ℓ n)

/-- The coefficient `c_{n,k}`: the number of chains with successive quotients of order `ℓ`
ending in the standard subgroup `lift k (stdCyc (n-2k)) ≅ ℤ/ℓ^(n-k) × ℤ/ℓ^k`. -/
noncomputable def coeff (k : ℕ) : ℕ := chainCount ℓ n n (lift ℓ n k (stdCyc ℓ n (n - 2 * k)))

open Classical in
/-- The cyclic subgroups of `G` of order `ℓ^j`. -/
noncomputable def cycSet (j : ℕ) : Finset (AddSubgroup (G ℓ n)) :=
  univ.filter fun C => ∃ c, C = AddSubgroup.zmultiples c ∧ addOrderOf c = ℓ ^ j

lemma mem_cycSet {j : ℕ} {C : AddSubgroup (G ℓ n)} :
    C ∈ cycSet ℓ n j ↔ ∃ c, C = AddSubgroup.zmultiples c ∧ addOrderOf c = ℓ ^ j := by
  simp [cycSet]

lemma cycSet_zero : cycSet ℓ n 0 = {⊥} := by
  ext C
  simp only [mem_cycSet, pow_zero, AddMonoid.addOrderOf_eq_one_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨c, rfl, rfl⟩; simp
  · rintro rfl; exact ⟨0, by simp, rfl⟩

lemma lift_map (g : G ℓ n ≃+ G ℓ n) (k : ℕ) (C : AddSubgroup (G ℓ n)) :
    lift ℓ n k (C.map g.toAddMonoidHom) = (lift ℓ n k C).map g.toAddMonoidHom := by
  ext x
  rw [lift, lift, AddSubgroup.mem_comap, AddSubgroup.mem_map_equiv, AddSubgroup.mem_map_equiv,
    AddSubgroup.mem_comap, smulHom_apply, smulHom_apply, map_nsmul]

/-- Chains ending at any `lift k C`, `C` cyclic of order `ℓ^(n-2k)`, number `c_{n,k}`. -/
lemma chainCount_lift (hn : 1 ≤ n) {k : ℕ} (hk : 2 * k ≤ n) {C : AddSubgroup (G ℓ n)}
    (hC : C ∈ cycSet ℓ n (n - 2 * k)) : chainCount ℓ n n (lift ℓ n k C) = coeff ℓ n k := by
  obtain ⟨c, rfl, hc⟩ := (mem_cycSet ℓ n).mp hC
  obtain ⟨g, hg⟩ := exists_addEquiv ℓ n hn (Nat.sub_le n (2 * k)) c hc
  have : AddSubgroup.zmultiples c = (stdCyc ℓ n (n - 2 * k)).map g.toAddMonoidHom := by
    rw [stdCyc, AddMonoidHom.map_zmultiples, AddEquiv.coe_toAddMonoidHom, hg]
  rw [this, lift_map, chainCount_map, coeff]

lemma coeff_zero : coeff ℓ n 0 = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ∀ H : AddSubgroup (G ℓ 0), H = ⊥ := fun H => by
      haveI : Subsingleton (G ℓ 0) := by
        simp only [G, pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    simp [coeff, chainCount, this]
  · have hlift : ∀ C, lift ℓ n 0 C = C := fun C => by ext x; simp [lift]
    have hord : addOrderOf (e1 ℓ n) = ℓ ^ n := by
      have h1 : ¬ ℓ ^ (n - 1) • e1 ℓ n = 0 := by
        intro h
        have := congrArg Prod.fst h
        simp only [e1, Prod.smul_fst, Prod.fst_zero] at this
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at this
        have := Nat.le_of_dvd (by have := hℓ.out.pos; positivity) this
        have := (Nat.pow_le_pow_iff_right hℓ.out.one_lt).mp this
        omega
      have h2 : ℓ ^ (n - 1 + 1) • e1 ℓ n = 0 := by
        rw [show n - 1 + 1 = n by omega]; exact pow_n_smul ℓ n _
      rw [addOrderOf_eq_prime_pow h1 h2, show n - 1 + 1 = n by omega]
    rw [coeff, hlift, stdCyc, show n - (n - 2 * 0) = 0 by omega, pow_zero, one_smul]
    exact chainCount_zmultiples ℓ n hn n _ hord

section Valid

variable {ℓ n}
variable (hn : 1 ≤ n) {k : ℕ} (hk : 2 * k ≤ n) {C : AddSubgroup (G ℓ n)}
  (hC : C ∈ cycSet ℓ n (n - 2 * k))
include hn hk hC

lemma le_range_of_mem : C ≤ (mulBy ℓ n (ℓ ^ k)).range := by
  obtain ⟨c, rfl, hc⟩ := (mem_cycSet ℓ n).mp hC
  rw [range_mulBy ℓ n (by omega)]
  refine AddSubgroup.zmultiples_le_of_mem (tor_mono ℓ n (by omega : n - 2 * k ≤ n - k) ?_)
  rw [mem_tor, ← hc]; exact addOrderOf_nsmul_eq_zero c

lemma map_lift : (lift ℓ n k C).map (mulBy ℓ n (ℓ ^ k)) = C := by
  rw [lift, AddSubgroup.map_comap_eq, inf_eq_right.mpr (le_range_of_mem hn hk hC)]

omit hn hk hC in
lemma tor_le_lift (k : ℕ) (C : AddSubgroup (G ℓ n)) : tor ℓ n k ≤ lift ℓ n k C :=
  AddSubgroup.ker_le_comap _ _

lemma card_lift : Nat.card (lift ℓ n k C) = ℓ ^ n := by
  have h := card_eq_card_map_mul (mulBy ℓ n (ℓ ^ k)) (lift ℓ n k C)
  have hker : (mulBy ℓ n (ℓ ^ k)).ker ≤ lift ℓ n k C := tor_le_lift k C
  rw [map_lift hn hk hC, inf_eq_right.mpr hker] at h
  obtain ⟨c, rfl, hc⟩ := (mem_cycSet ℓ n).mp hC
  have ht : Nat.card ((mulBy ℓ n (ℓ ^ k)).ker) = ℓ ^ k * ℓ ^ k := card_tor ℓ n (by omega)
  rw [h, ht, Nat.card_zmultiples, hc, ← pow_add, ← pow_add]
  congr 1; omega

lemma not_tor_succ_le_lift : ¬ tor ℓ n (k + 1) ≤ lift ℓ n k C := by
  intro h
  obtain ⟨c, hCc, hc⟩ := (mem_cycSet ℓ n).mp hC
  apply not_tor_one_le_zmultiples ℓ n hn c
  rw [← hCc]
  intro y hy
  have hy' : y ∈ (mulBy ℓ n (ℓ ^ k)).range := by
    rw [range_mulBy ℓ n (by omega)]; exact tor_mono ℓ n (by omega) hy
  obtain ⟨x, rfl⟩ := hy'
  have hx : x ∈ tor ℓ n (k + 1) := by
    rw [mem_tor, pow_succ, mul_comm, mul_smul]
    have := (mem_tor ℓ n).mp hy
    simpa using this
  exact h hx

end Valid

/-- **Combinatorial core of Lemma 5.2.** Grouping the chains of length `n` by their end `K`,
and `K` by `k = max {j | E[ℓ^j] ⊆ K}`, gives
`∑_K #chains(K) · F(K) = ∑_{k ≤ n/2} c_{n,k} ∑_{C cyclic, |C| = ℓ^(n-2k)} F(ℓ^{-k} C)`. -/
theorem chain_sum_decomp (hn : 1 ≤ n) {M : Type*} [AddCommMonoid M]
    (F : AddSubgroup (G ℓ n) → M) :
    ∑ K, chainCount ℓ n n K • F K =
      ∑ k ∈ range (n / 2 + 1), coeff ℓ n k • ∑ C ∈ cycSet ℓ n (n - 2 * k), F (lift ℓ n k C) := by
  classical
  have step1 : ∑ K, chainCount ℓ n n K • F K =
      ∑ K ∈ univ.filter (fun K : AddSubgroup (G ℓ n) => Nat.card K = ℓ ^ n),
        chainCount ℓ n n K • F K := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun K _ => ?_)
    split_ifs with h
    · rfl
    · have : chainCount ℓ n n K = 0 := by
        by_contra h'; exact h (card_of_chainCount_ne_zero ℓ n n K h')
      rw [this, zero_smul]
  have step2 : ∑ k ∈ range (n / 2 + 1), coeff ℓ n k •
        ∑ C ∈ cycSet ℓ n (n - 2 * k), F (lift ℓ n k C) =
      ∑ x ∈ (range (n / 2 + 1)).sigma (fun k => cycSet ℓ n (n - 2 * k)),
        chainCount ℓ n n (lift ℓ n x.1 x.2) • F (lift ℓ n x.1 x.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun C hC => ?_)
    have hk' : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
    rw [chainCount_lift ℓ n hn hk' hC]
  rw [step1, step2]
  symm
  refine Finset.sum_bij (fun x _ => lift ℓ n x.1 x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨k, C⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    dsimp only
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, card_lift hn (by omega) hx.2⟩
  · rintro ⟨k, C⟩ hx ⟨k', C'⟩ hx' heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx hx'
    have hk : 2 * k ≤ n := by omega
    have hk' : 2 * k' ≤ n := by omega
    simp only at heq
    have hkk : k = k' := by
      rcases lt_trichotomy k k' with hlt | heq' | hgt
      · exact absurd ((tor_mono ℓ n (by omega : k + 1 ≤ k')).trans
          ((tor_le_lift k' C').trans heq.symm.le)) (not_tor_succ_le_lift hn hk hx.2)
      · exact heq'
      · exact absurd ((tor_mono ℓ n (by omega : k' + 1 ≤ k)).trans
          ((tor_le_lift k C).trans heq.le)) (not_tor_succ_le_lift hn hk' hx'.2)
    subst hkk
    have : C = C' := by
      rw [← map_lift hn hk hx.2, ← map_lift hn hk' hx'.2, heq]
    subst this; rfl
  · intro K hK
    rw [Finset.mem_filter] at hK
    have hKcard := hK.2
    set k := Nat.findGreatest (fun j => tor ℓ n j ≤ K) n with hkdef
    have hkspec : tor ℓ n k ≤ K :=
      Nat.findGreatest_spec (P := fun j => tor ℓ n j ≤ K) (Nat.zero_le n)
        (by rw [tor_zero]; exact bot_le)
    have hkn : k ≤ n := Nat.findGreatest_le (P := fun j => tor ℓ n j ≤ K) n
    have hker : (mulBy ℓ n (ℓ ^ k)).ker ≤ K := hkspec
    have h2k : 2 * k ≤ n := by
      have h := AddSubgroup.card_le_of_le hkspec
      rw [card_tor ℓ n hkn, hKcard, ← pow_add] at h
      by_contra hlt
      have := Nat.pow_lt_pow_right hℓ.out.one_lt (show n < k + k by omega)
      omega
    have hnot : ¬ tor ℓ n (k + 1) ≤ K :=
      Nat.findGreatest_is_greatest (P := fun j => tor ℓ n j ≤ K) (n := n) (k := k + 1)
        (by omega) (by omega)
    set C := K.map (mulBy ℓ n (ℓ ^ k)) with hCdef
    have hKC : lift ℓ n k C = K := by
      rw [lift, hCdef, AddSubgroup.comap_map_eq, sup_eq_left.mpr hker]
    have hCnot : ¬ tor ℓ n 1 ≤ C := by
      intro h; apply hnot
      intro x hx
      rw [← hKC]
      apply h
      rw [mem_tor, smulHom_apply, smul_smul, ← pow_add, add_comm]
      exact (mem_tor ℓ n).mp hx
    obtain ⟨c, hCc, hc⟩ := exists_generator ℓ n hn C hCnot
    have hCcard : Nat.card C = ℓ ^ (n - 2 * k) := by
      have h := card_eq_card_map_mul (mulBy ℓ n (ℓ ^ k)) K
      rw [← hCdef, inf_eq_right.mpr hker] at h
      have ht : Nat.card ((mulBy ℓ n (ℓ ^ k)).ker) = ℓ ^ k * ℓ ^ k := card_tor ℓ n hkn
      rw [ht, hKcard, ← pow_add] at h
      have hpos : 0 < ℓ ^ (k + k) := by have := hℓ.out.pos; positivity
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      rw [← h, ← pow_add]; congr 1; omega
    refine ⟨⟨k, C⟩, ?_, hKC⟩
    simp only [Finset.mem_sigma, Finset.mem_range]
    exact ⟨by omega, (mem_cycSet ℓ n).mpr ⟨c, hCc, hc.trans hCcard⟩⟩

open Classical in
/-- **Unfolding `T^n`.**  If `T` sends the point `pt s K = (E/K, s_K)` to the sum of the
points `(E/K', s_{K'})` over `K' ⊇ K` with `[K' : K] = ℓ`, then `T^j(P)`, `P = pt s ⊥`, is the
sum over chains of length `j` (for `j ≤ n`). -/
theorem iterate_eq_chain_sum {S M : Type*} [AddCommMonoid M] (T : M →+ M)
    (pt : S → AddSubgroup (G ℓ n) → M)
    (hT : ∀ s (K : AddSubgroup (G ℓ n)), Nat.card K < ℓ ^ n →
      T (pt s K) = ∑ K' : AddSubgroup (G ℓ n),
        if K ≤ K' ∧ Nat.card K' = ℓ * Nat.card K then pt s K' else 0)
    (s : S) : ∀ j ≤ n, T^[j] (pt s ⊥) = ∑ K, chainCount ℓ n j K • pt s K := by
  classical
  intro j
  induction j with
  | zero => intro _; simp [chainCount, ite_smul]
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), map_sum]
    have hterm : ∀ K : AddSubgroup (G ℓ n), T (chainCount ℓ n j K • pt s K) =
        ∑ K', chainCount ℓ n j K • (if K ≤ K' ∧ Nat.card K' = ℓ * Nat.card K
          then pt s K' else 0) := by
      intro K
      rw [map_nsmul, ← Finset.smul_sum]
      by_cases h : chainCount ℓ n j K = 0
      · rw [h, zero_smul, zero_smul]
      · have hlt : Nat.card K < ℓ ^ n := by
          rw [card_of_chainCount_ne_zero ℓ n j K h]
          exact Nat.pow_lt_pow_right hℓ.out.one_lt (by omega)
        rw [hT s K hlt]
    rw [Finset.sum_congr rfl (fun K _ => hterm K), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun K' _ => ?_)
    rw [chainCount_succ, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun K _ => ?_)
    split_ifs <;> simp

/-- `T^cyc_{ℓ^m}` at the point with level structure `t`: the sum of `(E/C, t_C)` over the
cyclic subgroups `C` of order `ℓ^m`. -/
noncomputable def cycDivisor {S M : Type*} [AddCommMonoid M] (pt : S → AddSubgroup (G ℓ n) → M)
    (t : S) (m : ℕ) : M :=
  ∑ C ∈ cycSet ℓ n m, pt t C

open Classical in
/-- **Lemma 5.2 (`lem:decomp`).**  Model: `G = (ℤ/ℓⁿ)² ≅ E[ℓⁿ]`; `pt s K ∈ M` is the point
`(E/K, s_K)` (in the divisor group `M`); `dia` is the diamond operator `⟨ℓ⟩ : s ↦ ℓ s`.
Hypotheses: `hT` is the moduli description of the correspondence `T_ℓ`, and `hiso` the
isomorphism `(E/K, s_K) ≅ (E/ℓ^kK, (ℓ^k s)_{ℓ^kK})` induced by `[ℓ^k]` when `E[ℓ^k] ⊆ K`.
Conclusion: `T_ℓ^n(P) = ∑_{k ≤ n/2} c_{n,k} T^cyc_{ℓ^{n-2k}}(⟨ℓ⟩^k P)` with `c_{n,k} ∈ ℕ`
independent of `P`, and `c_{n,0} = 1`. -/
theorem result (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) {S M : Type*} [AddCommMonoid M]
    (T : M →+ M) (dia : S → S) (pt : S → AddSubgroup (G ℓ n) → M)
    (hT : ∀ s (K : AddSubgroup (G ℓ n)), Nat.card K < ℓ ^ n →
      T (pt s K) = ∑ K' : AddSubgroup (G ℓ n),
        if K ≤ K' ∧ Nat.card K' = ℓ * Nat.card K then pt s K' else 0)
    (hiso : ∀ s (k : ℕ) (K : AddSubgroup (G ℓ n)), 2 * k ≤ n → tor ℓ n k ≤ K →
      pt s K = pt (dia^[k] s) (K.map (mulBy ℓ n (ℓ ^ k))))
    (s : S) :
    T^[n] (pt s ⊥) =
        ∑ k ∈ range (n / 2 + 1), coeff ℓ n k • cycDivisor ℓ n pt (dia^[k] s) (n - 2 * k) ∧
      coeff ℓ n 0 = 1 := by
  refine ⟨?_, coeff_zero ℓ n⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cycDivisor, cycSet_zero, coeff_zero]
  rw [iterate_eq_chain_sum ℓ n T pt hT s n le_rfl, chain_sum_decomp ℓ n hn (pt s)]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
  rw [cycDivisor]
  congr 1
  refine Finset.sum_congr rfl (fun C hC => ?_)
  rw [hiso s k _ hk' (tor_le_lift k C), map_lift hn hk' hC]

end Paper60.IndependentWork.HeckeChainDecomposition
