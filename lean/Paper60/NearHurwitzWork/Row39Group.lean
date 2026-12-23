import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-! # A centralizer gap in groups of order `768`

The purely group-theoretic step in the exclusion of `#Aut = 768` for Table 1, row 39
(`X_Δ(128)`): if `G ≤ A` has order `256` and index `3`, conjugate elements of `A` have
centralizers of the same order in `A`, and the centralizers in `G` have index at most `3` in them.
So an element `z` commuting with at least `65` (hence at least `128`) elements of `G` cannot be
`A`-conjugate to an element `c` with at least five (hence at least eight) `G`-conjugates. -/

namespace Paper60.NearHurwitzWork

private theorem le_of_dvd_256 {d m : ℕ} (hd : d ∣ 256) (k : ℕ) (hm : m = 2 ^ k) (hk : k ≤ 8)
    (hlt : 2 ^ (k - 1) < d) : m ≤ d := by
  have hd' : d ∣ 2 ^ 8 := hd
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd'
  subst hm
  apply Nat.pow_le_pow_right (by norm_num)
  by_contra hlt'
  have : j ≤ k - 1 := by omega
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) this
  omega

/-- Centralizer gap: in a group of order 768 with a subgroup `G` of order 256, an element `z`
commuting with at least 65 elements of `G` cannot be conjugate to an element `c` having at least
five distinct `G`-conjugates. -/
theorem false_of_conj_centralizer_gap {A : Type*} [Group A] [Finite A] (hA : Nat.card A = 768)
    (G : Subgroup A) (hG : Nat.card G = 256) (z c a : A) (hc : c = a * z * a⁻¹)
    {ι : Type} [Finite ι] (hι : 65 ≤ Nat.card ι)
    (f : ι → A) (hf : Function.Injective f) (hfG : ∀ i, f i ∈ G)
    (hfz : ∀ i, f i * z = z * f i)
    {κ : Type} [Finite κ] (hκ : 5 ≤ Nat.card κ)
    (g : κ → A) (hgG : ∀ i, g i ∈ G)
    (hg : Function.Injective fun i => g i * c * (g i)⁻¹) : False := by
  -- `C_G(z)` has at least `65`, hence at least `128`, elements
  have h1 : Nat.card ι ≤ Nat.card ↥(Subgroup.centralizer {z} ⊓ G) := by
    refine Nat.card_le_card_of_injective
      (fun i ↦ (⟨f i, Subgroup.mem_inf.mpr ⟨?_, hfG i⟩⟩ : ↥(Subgroup.centralizer {z} ⊓ G))) ?_
    · rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.mp hh]
      exact (hfz i).symm
    · intro i j hij
      exact hf (congrArg Subtype.val hij)
  have h2 : Nat.card ↥(Subgroup.centralizer {z} ⊓ G) ∣ 256 := by
    rw [← hG]
    exact Subgroup.card_dvd_of_le inf_le_right
  have h3 : 128 ≤ Nat.card ↥(Subgroup.centralizer {z} ⊓ G) :=
    le_of_dvd_256 h2 7 (by norm_num) (by norm_num)
      (lt_of_lt_of_le (by norm_num) (hι.trans h1))
  have h4 : 128 ≤ Nat.card ↥(Subgroup.centralizer ({z} : Set A)) :=
    h3.trans (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le inf_le_left))
  -- the centralizer of `c` is at least as large
  have h5 : Nat.card ↥(Subgroup.centralizer ({z} : Set A)) ≤
      Nat.card ↥(Subgroup.centralizer ({c} : Set A)) := by
    refine Nat.card_le_card_of_injective
      (fun x ↦ (⟨a * x * a⁻¹, ?_⟩ : ↥(Subgroup.centralizer ({c} : Set A)))) ?_
    · rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff.mp hh, hc]
      have hx := (Subgroup.mem_centralizer_iff.mp x.2) z rfl
      calc a * z * a⁻¹ * (a * x * a⁻¹) = a * (z * x) * a⁻¹ := by group
        _ = a * (x * z) * a⁻¹ := by rw [hx]
        _ = a * x * a⁻¹ * (a * z * a⁻¹) := by group
    · intro x y hxy
      have := congrArg Subtype.val hxy
      simp only [mul_left_inj, mul_right_inj] at this
      exact Subtype.ext this
  set C : Subgroup A := Subgroup.centralizer ({c} : Set A) with hC
  have h6 : 128 ≤ Nat.card C := h4.trans h5
  have hCi : Nat.card C * C.index = 768 := by rw [Subgroup.card_mul_index, hA]
  have hGi : Nat.card G * G.index = 768 := by rw [Subgroup.card_mul_index, hA]
  have hG3 : G.index = 3 := by rw [hG] at hGi; omega
  have hC6 : C.index ≤ 6 := by
    by_contra hlt
    have : 128 * 7 ≤ Nat.card C * C.index := Nat.mul_le_mul h6 (by omega)
    omega
  -- `L = C_G(c)` has at least `43`, hence at least `64`, elements
  have hLi : Nat.card ↥(C ⊓ G) * (C ⊓ G).index = 768 := by rw [Subgroup.card_mul_index, hA]
  have hL18 : (C ⊓ G).index ≤ 18 := by
    refine (Subgroup.index_inf_le (H := C) (K := G)).trans ?_
    rw [hG3]
    omega
  have hL43 : 43 ≤ Nat.card ↥(C ⊓ G) := by
    by_contra hlt
    have : Nat.card ↥(C ⊓ G) * (C ⊓ G).index ≤ 42 * 18 := Nat.mul_le_mul (by omega) hL18
    omega
  have hLd : Nat.card ↥(C ⊓ G) ∣ 256 := by
    rw [← hG]
    exact Subgroup.card_dvd_of_le inf_le_right
  have hL64 : 64 ≤ Nat.card ↥(C ⊓ G) :=
    le_of_dvd_256 hLd 6 (by norm_num) (by norm_num) (lt_of_lt_of_le (by norm_num) hL43)
  have hrel : (C ⊓ G).relIndex G * G.index = (C ⊓ G).index :=
    Subgroup.relIndex_mul_index inf_le_right
  have hr4 : (C ⊓ G).relIndex G ≤ 4 := by
    by_contra hlt
    rw [hG3] at hrel
    have : 64 * (5 * 3) ≤ Nat.card ↥(C ⊓ G) * (C ⊓ G).index := by
      rw [← hrel]
      exact Nat.mul_le_mul hL64 (Nat.mul_le_mul (by omega) le_rfl)
    omega
  -- five distinct conjugates give five distinct cosets of `C_G(c)` in `G`
  have h7 : Nat.card κ ≤ Nat.card (↥G ⧸ (C ⊓ G).subgroupOf G) := by
    refine Nat.card_le_card_of_injective
      (fun i ↦ (QuotientGroup.mk (⟨g i, hgG i⟩ : ↥G) : ↥G ⧸ (C ⊓ G).subgroupOf G)) ?_
    intro i j hij
    apply hg
    have hmem := QuotientGroup.eq.mp hij
    rw [Subgroup.mem_subgroupOf] at hmem
    have hcen := (Subgroup.mem_centralizer_iff.mp (Subgroup.mem_inf.mp hmem).1) c rfl
    change c * ((g i)⁻¹ * g j) = (g i)⁻¹ * g j * c at hcen
    change g i * c * (g i)⁻¹ = g j * c * (g j)⁻¹
    calc g i * c * (g i)⁻¹ = g i * (c * ((g i)⁻¹ * g j)) * (g j)⁻¹ := by group
      _ = g i * ((g i)⁻¹ * g j * c) * (g j)⁻¹ := by rw [hcen]
      _ = g j * c * (g j)⁻¹ := by group
  have h8 : Nat.card (↥G ⧸ (C ⊓ G).subgroupOf G) = (C ⊓ G).relIndex G :=
    (Subgroup.index_eq_card _).symm
  omega

end Paper60.NearHurwitzWork
