# Table 1, row 32: the Hecke tests at 11 for X_Δ(69)

20 December 2026 · branch `claude/paper60-integrate-w2` (worktree `~/automorphisms_XDelta_hecke127`) ·
Lean 4.37.0-rc1 · Claude Opus 5.5

Table 1 rows are zero based. Row 32 is X = X_Δ(69) with Δ = ⟨−1, 44⟩ =
{1, 4, 5, 11, 13, 14, 16, 17, 20, 25, 31, 38, 44, 49, 52, 53, 55, 56, 58, 64, 65, 68}, of index two in (ℤ/69)ˣ.
X has genus 13 and is an unramified double cover of X₀(69), which has genus 7. The relative diamond is δ = ⟨2⟩. The good
prime 11 lies in Δ.

## Endpoints

The endpoints are in the FLT companion [CheckTable1Row32](../../../companions/ogg-port/CheckTable1Row32.lean):

```lean
theorem Paper60.OpusFour.table1_row32_hecke_tests :
    CuspTests 69 X0Batch.Cover69.Da Row32.d2 11 ((X - 4) * (X ^ 2 + 6 * X + 4)) X
theorem Paper60.OpusFour.table1_row32_full_aut_of_base
    (hbase : ∀ a : Analytic.Aut (gammaDelta 69 ⊤), Analytic.IsModular a) :
    let r := NormalizerLean.Table1.entries (32 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 13 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a
```

- `table1_row32_hecke_tests` is `OpusBases.T1R32.cusp_tests`.
- `table1_row32_full_aut_of_base hbase` is `row32_of_cusp_tests hbase table1_row32_hecke_tests`
  (`row32_of_cusp_tests` is in `CheckOpusFourRemaining`).
- [Check69](../../../companions/ogg-port/Check69.lean) supplies `hbase` from
  `Paper60.OpusBases.X69.full69.2.2` and proves `Paper60.OpusFour.table1_row32_full_aut`
  and `Paper60.OpusFour.table1_row32_fourier_full_aut`. See the [proof and replay notes](../../../notes/2026-12-20-x69.md).

`#print axioms` reports `propext`, `Classical.choice` and `Quot.sound` for both theorems.

## The argument for the two Hecke tests

The tests concern `SX = S₂(Γ_Δ(69))` with its native operators:
- `delta = diamondH … Row32.d2` is the restriction of Tau Ceti's diamond ⟨2⟩ on S₂(Γ₁(69)).
- `T11X = heckeH … 11` is the restriction of Tau Ceti's T₁₁.

The characters of (ℤ/69)ˣ trivial on Δ are 1 and χ₆₉ = (−3/·)(−23/·), and χ₆₉(2) = −1. So δ = 1 is S₂(Γ₀(69))
(dimension 7) and δ = −1 is S₂(69, χ₆₉) (dimension 6).

1. **The coefficients of T₁₁** (`Hecke.coeffX_T11X`). Tau Ceti's Γ₁ formula gives
   aₙ(T₁₁f) = a₁₁ₙ(f) + 11·[11 ∣ n]·a_{n/11}(⟨11⟩f). Every sample index below is prime to 11, so only
   aₙ(T₁₁f) = a₁₁ₙ(f) is used and ⟨11⟩ never enters.
2. **The plus family** (`Forms.plusPiece`). It consists of the restrictions to Γ_Δ(69) of the coordinates
   `X69.y` of S₂(Γ₀(69)) from `OpusBases.X69.Forms` (imported, not modified):
   - y₀ = 69a, and y₁, …, y₆ is the echelon basis (yⱼ = qʲ + O(q⁷)) of the w₂₃ = −1 part.
   - Every diamond fixes them, since they are Γ₀(69)-invariant.
   - Their coefficients through q³⁰⁰ are the checked table `X69.jy` (`X69.tab_y`), and they are independent on
     the samples 1, …, 7 (`X69.yCheck`, scaled inverse ×4).
3. **The minus family** (`Forms.minusPiece`). Let W₁ = η(τ)η(23τ) and W₃ = W₁(3τ) (`X69.W`; weight one,
   nebentypus (−23/·)), and F₁ = 6E₁^{1,(−3/·)}(τ) = θ_{A₂} and F₂₃ = F₁(23τ) (`T1R32.F`, Tau Ceti's normalized
   weight-one Eisenstein series, B₁,₍₋₃/·₎ = −1/3; weight one, nebentypus (−3/·)). The family is
   - the four products W₁F₁, W₁F₂₃, W₃F₁, W₃F₂₃ (`prodX`);
   - U₃(W₁F₁), U₃(W₁F₂₃), where U₃ = `heckeH … 3` (Tau Ceti's T₃; since 3 ∣ 69 the diamond term vanishes and
     aₙ(U₃f) = a₃ₙ(f), `coeffX_U3X`).

   Each product transforms under γ ∈ Γ₀(69) by (−23/d)(−3/d) = χ₆₉(d) (`prod_slash`). This is 1 on Γ_Δ(69)
   (a finite check on the residues of Δ, `chi69Z_of_mem`), so the product is a form on Γ_Δ(69). It vanishes at
   every cusp because W does, so no Eisenstein cuspidality argument is needed. δ acts by χ₆₉(2) = −1
   (`delta_prodX`), and also on the U₃ images, since U₃ commutes with δ. The products' tables through q³⁰⁰ are
   Cauchy products of the checked tables `X69.jW1`, `X69.jW3` and `jF1`, `jF23` (`ProdData`). The U₃ images
   are needed: U₃(W₃F) = W₁F, but the four products span only a 4-dimensional subspace, and adding U₃(W₁F₁),
   U₃(W₁F₂₃) gives rank 6 (samples 1, 2, 3, 4, 6, 8, scaled inverse ×54).
4. **The dimension bound** (`Dimension.finrank_SX_le`: dim SX ≤ 13). Take the nonzero form g = W₁F₁
   (a₁ = 1).
   - `W2.canonical_coordinates` makes f ↦ f/g an injective linear map into L(D_g), where D_g is effective of
     degree 2·13 − 2 = 24.
   - Clifford's theorem (`Divisor.two_mul_dim_le_degree_add_two`) gives dim L(D_g) ≤ 13.
5. **The spans** (`Hecke.mem_Wp_of_delta`, `mem_Wm_of_delta`). Both families are independent on their samples.
   The two spans meet trivially, because they lie in the eigenspaces δ = ±1. Together they have dimension
   7 + 6 = 13 ≥ dim SX, so they are exactly the δ = 1 and δ = −1 eigenspaces.
6. **T₁₁ on the bases** (`T11X_plusPiece`, `T11X_minusPiece`). T₁₁ preserves each eigenspace, because it commutes
   with δ. Comparing sample coefficients (a₁₁ₙ for n ≤ 7 on the plus side, n ≤ 8 on the minus side, so at most
   a₂₆₄ of the products for the U₃ images) gives
   - plus: T₁₁yᵢ = Σⱼ M j i yⱼ with `Samples.Plus.heckeMat`
     M = [[4,0,0,0,0,0,0],[0,−2,0,0,2,0,0],[0,−2,2,0,0,−2,0],[0,−2,−2,−4,−2,0,−2],[0,8,2,0,2,2,0],[0,−4,−4,0,0,0,0],
     [0,0,−4,−2,0,2,−2]], whose characteristic polynomial is (x − 4)³(x² + 6x + 4)² and which satisfies
     M³ + 2M² − 20M − 16 = (M − 4)(M² + 6M + 4) = 0 (`Plus.annihilator`, with the powers M⁰, …, M³);
   - minus: T₁₁ = 0, since a₁₁ₙ = 0 for all six forms and all six samples (`Minus.hecke_samples`).
7. **The conclusion** (`T11X_plus`, `T11X_minus`, `cusp_tests`). `aeval T₁₁ ((X − 4)(X² + 6X + 4)) = 0` on δ = 1
   (written as Σₖ cₖXᵏ, `plus_poly`), and T₁₁ = 0 on δ = −1. `cusp_tests` states both with `Polynomial.aeval`
   over ℤ, in the form of `CuspTests`.

The values are checked independently by [check.sage](check.sage) and [check.m](check.m), which are not Lean
premises:
- Sage (modular symbols, no eta quotients or products): dim S₂(Γ_Δ(69)) = 13 = genus (`GammaH(69, [44, 68])`);
  T₁₁ on S₂(Γ₀(69)) has characteristic polynomial (x − 4)³(x² + 6x + 4)² and minimal polynomial
  (x − 4)(x² + 6x + 4); on S₂(69, χ₆₉) it has characteristic polynomial x⁶ and minimal polynomial x. The six minus
  forms lie in S₂(69, χ₆₉) and span it, and the table `X69.jy 0` agrees with the q-expansion of the elliptic curve
  69a1 through q³⁰⁰.
- Magma V2.30-1 (`ModularSymbols(χ, 2, +1)`) gives the same characteristic and minimal polynomials.

Exploration (Sage, not used in the proof): on S₂(69, χ₆₉) also T₅ = T₇ = 0, T₂ has the irreducible
characteristic polynomial x⁶ + 12x⁴ + 36x² + 23 and T₁₃ has (x³ − 39x − 74)². So the space is a single Galois orbit,
and the vanishing of T₅, T₇, T₁₁ at primes inert in ℚ(√−23) is consistent with CM by ℚ(√−23). The CM claim itself was
not checked.

## Files

| Module | Kind | Content |
|---|---|---|
| `Paper60/OpusBases/T1R32/ProdData.lean` | generated | `chi3Z`, `fZ`, tables `jF1`, `jF23`, `jQ0` … `jQ3` with their checks |
| `Paper60/OpusBases/T1R32/Samples.lean` | generated | T₁₁ matrix on `X69.y`, its powers, annihilator; minus samples and scaled inverse |
| `Paper60/OpusBases/T1R32/Eis.lean` | hand-written | χ₃ = (−3/·), `F t`, `coeff_F`, `slash_F`, `sgn_mul_sgn3` |
| `Paper60/OpusBases/T1R32/Forms.lean` | hand-written | `SX`, `delta`, `U3X`, `coeffX`, `prodX`, `minusPiece`, `plusPiece`, δ on both families |
| `Paper60/OpusBases/T1R32/Dimension.lean` | hand-written | `finrank_SX_le`, `finiteDimensional_SX` |
| `Paper60/OpusBases/T1R32/Hecke.lean` | hand-written | `T11X`, spans, `T11X_plus`, `T11X_minus`, `cusp_tests` |
| `companions/ogg-port/CheckTable1Row32.lean` | hand-written | `table1_row32_hecke_tests`, `table1_row32_full_aut_of_base` |
| `certificates/opusbases/t1r32/generate.py` | generator | writes `ProdData.lean` and `Samples.lean` |
| `certificates/opusbases/t1r32/check.sage` | cross-check | Sage's Hecke polynomials, the minus span, 69a; not a premise |
| `certificates/opusbases/t1r32/check.m` | cross-check | Magma's Hecke polynomials; not a premise |

The generator reads (does not write) `Paper60/OpusBases/X69/{ProdData,Data}.lean`: it decodes `X69.jy` and
cross-checks `X69.jW1`, `jW3`, `jE1`, `jE3` and y₁, …, y₆ against its own eta and Eisenstein products.

The Paper60 modules are not imported from `Paper60.lean` yet. `replay.sh` builds only `Paper60`, so the integrator must
add `import Paper60.OpusBases.T1R32.Hecke` (and import `X69.Forms` through it) before the companion audit can compile
`CheckTable1Row32`.

### MD5

```
fefb7c81b0a59fc398142fdccdc406d0  Paper60/OpusBases/T1R32/ProdData.lean   (generated)
ec6f0b40290e64abc5bda1e1b06d8ea8  Paper60/OpusBases/T1R32/Samples.lean    (generated)
d0da5dc4c556846e60edc23038fb7e87  certificates/opusbases/t1r32/generate.py
```

## Replay

Run from `lean/`. Use a memory cap on every Lean call, as in the worker instructions.

```bash
python3 -I -B certificates/opusbases/t1r32/generate.py   # rewrites ProdData.lean, Samples.lean byte for byte
md5sum Paper60/OpusBases/T1R32/ProdData.lean Paper60/OpusBases/T1R32/Samples.lean
lake build Paper60.OpusBases.T1R32.Hecke
for m in ProdData Samples Eis Forms Dimension Hecke; do lake env leanchecker -v Paper60.OpusBases.T1R32.$m; done
sage certificates/opusbases/t1r32/check.sage             # from lean/; prints "ok"
magma -b certificates/opusbases/t1r32/check.m
```

For the companion, follow `companions/ogg-port/replay.sh` and `audit.py`. `CheckTable1Row32` imports
`CheckOpusFourRemaining`. Its companion closure has 48 `Check*` modules (the 47 of `CheckOpusFourRemaining` and
itself) and 8 of the 13 `companions/gonality` modules from `verify.sh`.

## Checks run (20 December 2026)

- `lake build Paper60.OpusBases.T1R32.Hecke` succeeds, with no warnings in the new modules (ProdData 66 s, the other
  five modules a few seconds each). `#print axioms` gives the three standard axioms for every listed declaration.
- `lake env leanchecker -v` exits 0 on ProdData, Samples, Eis, Forms, Dimension and Hecke.
- The companion was compiled in the environment of `replay.sh`, with outputs in `lean/.lake/claude-t1r32/companion/`:
  - `LEAN_PATH` = that directory, then `~/paper60-replay/flt/.lake/paper60-flt/lib/lean`, then the worktree's
    `lake env` path.
  - The 13 gonality modules of `verify.sh` and the 47 `Check*` modules of the closure of `CheckOpusFourRemaining`
    were compiled first, then `CheckTable1Row32`. The `Check84*` modules are not in the closure.
  - Both `#print axioms` lines report `[propext, Classical.choice, Quot.sound]`.
  - `leanchecker -v CheckTable1Row32` exits 0.
- The generator was rerun after the generated files were removed. Both files came back byte-identical (MD5 above).
- `check.sage` (Sage, `/opt/sage`) prints `ok`, and `check.m` (Magma V2.30-1) prints the polynomials above.
- No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or `extern` occurs in the new files.
