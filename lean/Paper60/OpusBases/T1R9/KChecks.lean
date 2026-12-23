import Paper60.OpusBases.T1R9.KData
import Paper60.OpusBases.T1R9.GeoData

/-! # Kernel checks of the `ℤ[e]`-data of `T1R9.KData`

All statements are identities in `ℤ[e]` (`T1R9.K5`) or among integers, checked by
`decide +kernel`. They are transported to `ℂ` through `ev` in `T1R9.Lines` and `T1R9.Inv`. -/

namespace Paper60.OpusBases.T1R9

/-! ### Operations on vectors and matrices over `ℤ[e]` -/

/-- `ω_k = Σ_l ptK k l · NZ l`. -/
def omK (k : Fin 5) (a b : Fin 5) : K5 := ∑ l, NZ l a b • ptK k l

/-- `u ∧ v`. -/
def wedgeK (u v : Fin 5 → K5) (a b : Fin 5) : K5 := kmul (u a) (v b) - kmul (u b) (v a)

/-- `W u`. -/
def kmv (W : Fin 5 → Fin 5 → K5) (u : Fin 5 → K5) (a : Fin 5) : K5 := kdot (W a) u

/-- `Ω(s)` over `ℤ[e]`. -/
def OmK (s : Fin 6 → K5) (a b : Fin 5) : K5 := ∑ i, AZ i a b • s i

/-- The normalized points of the line `ℓ_ij`. -/
def nK (i j m : Fin 5) (t : Fin 6) : K5 := kmul (cK i j m) (sK i j m t)

/-- `nᵀ Q n`. -/
def kquad (Q : Matrix (Fin 6) (Fin 6) ℤ) (n : Fin 6 → K5) : K5 :=
  ∑ a, ∑ b, Q a b • kmul (n a) (n b)

/-- The values of the residual quadric (twice `q_C`) at the normalized points. -/
def vK (i j m : Fin 5) : K5 := kquad (QZ 0) (nK i j m)

def E1K (i j : Fin 5) : K5 := ∑ m, vK i j m

def P2K (i j : Fin 5) : K5 := ∑ m, kmul (vK i j m) (vK i j m)

/-- Adjacency in the pentagon `0 − 1 − 2 − 3 − 4 − 0`. -/
def adj (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

instance : DecidableRel adj := fun i j => by unfold adj; infer_instance

/-- The denominator of the invariant: `49` on edges, `25` on diagonals. -/
def den (i j : Fin 5) : ℤ := if adj i j then 49 else 25

/-- Horner evaluation in `ℤ[e]`. -/
def khorner : List ℤ → K5 → K5
  | [], _ => 0
  | c :: cs, a => kofInt c + kmul a (khorner cs a)

/-! ### The annihilator and the five decomposable forms -/

theorem NZ_skew : ∀ l a b, NZ l b a = -NZ l a b := by decide +kernel

theorem NZ_ann : ∀ l i, ∑ a, ∑ b, AZ i a b * NZ l a b = 0 := by decide +kernel

theorem NZ_piv : ∀ l l', NZ l (pivN l').1 (pivN l').2 = if l = l' then 1 else 0 := by
  decide +kernel

theorem ptK_one : ∀ k, ptK k 1 = kofInt 25 := by decide +kernel

/-- `25⁵ U(a/25) = 0` for `U = 5X⁵ + 21X⁴ + 8X³ − 59X² − 75X − 25`, `a = ptK k 0`. -/
theorem ptK_root : ∀ k, khorner [-25 ^ 6, -75 * 25 ^ 4, -59 * 25 ^ 3, 8 * 25 ^ 2, 21 * 25, 5]
    (ptK k 0) = 0 := by decide +kernel

theorem ptK_two : ∀ k, (5 * 25 ^ 3 : ℤ) • ptK k 2 =
    -khorner [-60 * 25 ^ 4, -96 * 25 ^ 3, -11 * 25 ^ 2, 32 * 25, 10] (ptK k 0) := by decide +kernel

theorem ptK_three : ∀ k, (5 * 25 ^ 3 : ℤ) • ptK k 3 =
    khorner [-135 * 25 ^ 4, -228 * 25 ^ 3, -21 * 25 ^ 2, 69 * 25, 20] (ptK k 0) := by decide +kernel

theorem root_inv : ∀ i j, i ≠ j → kmul (ptK i 0 - ptK j 0) (rootInv i j).1 =
    kofInt (rootInv i j).2 ∧ (rootInv i j).2 ≠ 0 := by decide +kernel

theorem omK_decomp : ∀ k a b, kmul (omK k (rowA k).1 (rowA k).2) (omK k a b) =
    wedgeK (omK k (rowA k).1) (omK k (rowA k).2) a b := by decide +kernel

theorem om_inv : ∀ k, kmul (omK k (rowA k).1 (rowA k).2) (omInv k).1 = kofInt (omInv k).2 ∧
    (omInv k).2 ≠ 0 := by decide +kernel

theorem om_nonprop : ∀ i j, i ≠ j →
    kmul (kmul (omK i (npPos i j).1.1 (npPos i j).1.2) (omK j (npPos i j).2.1 (npPos i j).2.2) -
      kmul (omK i (npPos i j).2.1 (npPos i j).2.2) (omK j (npPos i j).1.1 (npPos i j).1.2))
      (npInv i j).1 = kofInt (npInv i j).2 ∧ (npInv i j).2 ≠ 0 := by decide +kernel

/-! ### The lines -/

theorem yK_symm : ∀ i j, yK i j = yK j i := by decide +kernel

theorem yK_ker : ∀ i j, i ≠ j → kmv (omK i) (yK i j) = 0 ∧ kmv (omK j) (yK i j) = 0 := by
  decide +kernel

theorem y_inv : ∀ i j, i ≠ j → kmul (yK i j (ypiv i j)) (yInv i j).1 = kofInt (yInv i j).2 ∧
    (yInv i j).2 ≠ 0 := by decide +kernel

/-- **The kernel certificate**: the functional `u ↦ D (u_a y_p − u_p y_a)` is a combination of
the rows of `ω_i` and `ω_j`. -/
theorem ker_cert : ∀ i j a b, i ≠ j →
    kerD i j • ((if a = b then yK i j (ypiv i j) else 0) -
      (if ypiv i j = b then yK i j a else 0)) =
    ∑ r, kmul (kerA i j a r) (omK i r b) + ∑ r, kmul (kerB i j a r) (omK j r b) := by
  decide +kernel

theorem kerD_ne : ∀ i j, kerD i j ≠ 0 := by decide +kernel

/-! ### The points where the lines meet -/

theorem sK_symm : ∀ i j m, sK i j m = sK j i m := by decide +kernel

theorem sK_wedge' : ∀ i j m k l : Fin 5, [i, j, m, k, l].Nodup →
    OmK (sK i j m) = wedgeK (yK i j) (yK k l) := by
  decide +kernel

theorem sK_wedge (i j m k l : Fin 5) (h1 : i ≠ j) (h2 : i ≠ m) (h3 : i ≠ k) (h4 : i ≠ l)
    (h5 : j ≠ m) (h6 : j ≠ k) (h7 : j ≠ l) (h8 : m ≠ k) (h9 : m ≠ l) (h10 : k ≠ l) :
    OmK (sK i j m) = wedgeK (yK i j) (yK k l) := by
  apply sK_wedge'
  simp [List.nodup_cons, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-! ### Normalization and the invariant -/

theorem nK_sum : ∀ i j, i ≠ j → ∑ m, nK i j m = 0 := by decide +kernel

theorem cK_diag : ∀ i j, cK i j i = 0 ∧ cK i j j = 0 := by decide +kernel

theorem comp3_spec : ∀ i j, i ≠ j → ∀ m, (m ≠ i ∧ m ≠ j ↔
    (m = (comp3 i j).1 ∨ m = (comp3 i j).2.1 ∨ m = (comp3 i j).2.2)) := by decide +kernel

theorem comp3_ne : ∀ i j, i ≠ j → (comp3 i j).1 ≠ (comp3 i j).2.1 ∧
    (comp3 i j).1 ≠ (comp3 i j).2.2 ∧ (comp3 i j).2.1 ≠ (comp3 i j).2.2 := by decide +kernel

theorem minor_inv : ∀ i j, i ≠ j →
    kmul (kmul (nK i j (comp3 i j).1 (cord i j).1) (nK i j (comp3 i j).2.1 (cord i j).2) -
      kmul (nK i j (comp3 i j).1 (cord i j).2) (nK i j (comp3 i j).2.1 (cord i j).1))
      (minorInv i j).1 = kofInt (minorInv i j).2 ∧ (minorInv i j).2 ≠ 0 := by decide +kernel

theorem cK_inv : ∀ i j, i ≠ j → ∀ m, m ≠ i → m ≠ j → ∃ b n, kmul (cK i j m) b = kofInt n ∧ n ≠ 0 := by
  intro i j hij m hi hj
  have h := (comp3_spec i j hij m).mp ⟨hi, hj⟩
  have hc : ∀ i j, i ≠ j → ∀ t : Fin 3,
      kmul (cK i j (![(comp3 i j).1, (comp3 i j).2.1, (comp3 i j).2.2] t)) (cInv i j t).1 =
        kofInt (cInv i j t).2 ∧ (cInv i j t).2 ≠ 0 := by decide +kernel
  rcases h with rfl | rfl | rfl
  · exact ⟨_, _, (hc i j hij 0).1, (hc i j hij 0).2⟩
  · exact ⟨_, _, (hc i j hij 1).1, (hc i j hij 1).2⟩
  · exact ⟨_, _, (hc i j hij 2).1, (hc i j hij 2).2⟩

theorem inv_values : ∀ i j, i ≠ j →
    den i j • P2K i j = (19 : ℤ) • kmul (E1K i j) (E1K i j) := by decide +kernel

theorem e1_inv : ∀ i j, i ≠ j → kmul (E1K i j) (e1Inv i j).1 = kofInt (e1Inv i j).2 ∧
    (e1Inv i j).2 ≠ 0 := by decide +kernel

/-! ### A frame of lines -/

theorem Y_inv : ∀ a b, ∑ c, kmul (YiK a c) (yK (ybas b).1 (ybas b).2 c) =
    if a = b then kofInt dYi else 0 := by decide +kernel

theorem dYi_ne : dYi ≠ 0 := by decide

theorem y6_comb : ∀ c, dY • yK y6.1 y6.2 c = ∑ a, kmul (cY a) (yK (ybas a).1 (ybas a).2 c) := by
  decide +kernel

theorem dY_ne : dY ≠ 0 := by decide

theorem cY_inv : ∀ a, kmul (cY a) (cYInv a).1 = kofInt (cYInv a).2 ∧ (cYInv a).2 ≠ 0 := by
  decide +kernel

theorem ybas_ne : ∀ a, (ybas a).1 ≠ (ybas a).2 := by decide

theorem y6_ne : y6.1 ≠ y6.2 := by decide

end Paper60.OpusBases.T1R9
