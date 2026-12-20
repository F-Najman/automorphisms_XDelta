# Table 1, row 19: X_Δ(44) has exactly 8 automorphisms, all modular

20 December 2026 · branch `claude/paper60-integrate-w2` (worktree `~/automorphisms_XDelta_hecke127`) ·
Lean 4.37.0-rc1 · Claude Opus 5.5

Table 1 rows are zero based. Row 19 is X = X_Δ(44) with Δ = ⟨−1, 7⟩ = {1, 5, 7, 9, 19, 25, 35, 37, 39, 43}.
X has genus 8 and is a ramified double cover of X₀(44), which has genus 4. The relative diamond is
δ = ⟨3⟩.

## Endpoint

The endpoint is in the FLT companion
[CheckTable1Row19](../../../companions/ogg-port/CheckTable1Row19.lean):

```lean
theorem Paper60.OpusFour.table1_row19_full_aut :
    let r := NormalizerLean.Table1.entries (19 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 8 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a
theorem Paper60.OpusFour.table1_row19_hecke_tests :
    CuspTests 44 Ramified44.Da Row19.u3 3 ((X - 1) * (X + 1)) (X ^ 2 + 3)
```

The proof is `row19_of_cusp_tests OpusBases.X44.full44.2.2 table1_row19_hecke_tests`:
- `row19_of_cusp_tests` is in `CheckOpusFourRemaining`.
- `OpusBases.X44.full44` says that every automorphism of X₀(44) is modular.
- The Hecke tests are `OpusBases.T1R19.cusp_tests`.

`#print axioms` reports `propext`, `Classical.choice` and `Quot.sound` for both theorems.

## The argument for the two Hecke tests

The tests concern `SX = S₂(Γ_Δ(44))` with its native operators:
- `delta = diamondH … ⟨3⟩` is the restriction of Tau Ceti's diamond operator on S₂(Γ₁(44)).
- `T3X = heckeH … 3` is the restriction of Tau Ceti's T₃.

1. **The coefficients of T₃** (`coeffX_T3X`). The coefficient formula is Tau Ceti's Γ₁ formula. Since 3 ∉ Δ, the
   diamond ⟨3⟩ is δ, so aₙ(T₃f) = a₃ₙ(f) + 3·[3 ∣ n]·a_{n/3}(δf).
2. **The plus family** (`Forms.plusPiece`). It consists of the restrictions to Γ_Δ(44) of the basis
   `X44.base = (η₁²η₁₁², η₂²η₂₂², η₄²η₄₄², 44a)` of S₂(Γ₀(44)). Here 44a = η(2τ)η(22τ)·2E₁^{1,(·/11)}(2τ), as in
   `OpusBases.X44.Forms`.
   - Every diamond fixes these forms, because they are Γ₀(44)-invariant.
   - Their coefficients below q³⁷ are the checked table `X44.jb`.
3. **The minus family** (`MinusData`, `Forms.minusPiece`). It consists of four eta quotients with exponents (in the
   divisor order 1, 2, 4, 11, 22, 44):
   - (0, 0, 1, 4, −2, 1);
   - (1, −2, 4, 1, 0, 0);
   - (1, 0, 0, 1, −2, 4);
   - (4, −2, 1, 0, 0, 1).

   They are weight-two cusp forms on Γ_Δ(44) with character (44/·), which is trivial on −1 and 7 and equals −1 at 3.
   So δ acts by −1 on them. Their q-expansions through q¹⁸ are checked Euler stage by Euler stage.
4. **The dimension bound** (`Dimension.finrank_SX_le`: dim SX ≤ 8). Take the nonzero form g = `minusPiece 0`.
   - `W2.canonical_coordinates` makes f ↦ f/g an injective linear map into L(D_g), where D_g is effective of degree
     2·8 − 2 = 14.
   - Clifford's theorem (`Divisor.two_mul_dim_le_degree_add_two`) gives dim L(D_g) ≤ 8.

   Eta-quotient denominators and layered pole divisors are not needed.
5. **The spans** (`Hecke.mem_Wp_of_delta`, `mem_Wm_of_delta`). Each family is independent on its sample coefficients:
   - plus: 1, 2, 3, 4, with scaled inverse ×2;
   - minus: 1, 2, 3, 6, with scaled inverse ×4.

   The two spans meet trivially, because they lie in the eigenspaces δ = ±1. Together they have dimension 8 ≥ dim SX,
   so they are exactly the δ = 1 and δ = −1 eigenspaces.
6. **T₃ on the bases** (`T3X_plusPiece`, `T3X_minusPiece`). T₃ preserves each eigenspace, because it commutes with δ.
   So comparing the sample coefficients of T₃fᵢ (up to q¹² for plus and q¹⁸ for minus) gives the matrix of T₃:
   - plus: diag(−1, −1, −1, 1), since 11a has a₃ = −1 and 44a has a₃ = 1;
   - minus: [[−1, 0, 1, 0], [0, 1, 0, −4], [−4, 0, 1, 0], [0, 1, 0, −1]] (`Samples.Minus.heckeMat`; T₃fᵢ = ∑ⱼ M j i fⱼ),
     whose square is −3.
7. **The conclusion** (`T3X_plus`, `T3X_minus`, `cusp_tests`). (T₃ − 1)(T₃ + 1) = 0 on δ = 1, and T₃² + 3 = 0 on
   δ = −1. `cusp_tests` states both with `Polynomial.aeval` over ℤ, in the form of `CuspTests`.

The values are checked independently by [check.sage](check.sage), which is not a Lean premise. It uses Sage's modular
symbols and no eta quotients:
- T₃ on S₂(Γ₀(44)) has characteristic polynomial (x − 1)(x + 1)³;
- T₃ on S₂(44, (44/·)) has characteristic polynomial (x² + 3)², and dim S₂(Γ_Δ(44)) = 8.

Magma V2.30-1 gives the same two characteristic polynomials.

## Files

| Module | Kind | Content |
|---|---|---|
| `Paper60/OpusBases/T1R19/MinusData.lean` | generated | minus exponents, `minusSeries`, Euler-stage certificates, `minusJet_coeff` |
| `Paper60/OpusBases/T1R19/Samples.lean` | generated | sample matrices, the T₃ matrices and their powers, annihilators, `hecke_samples` |
| `Paper60/OpusBases/T1R19/Forms.lean` | hand-written | `SX`, `delta`, `minusPiece`, `plusPiece`, δ on both families |
| `Paper60/OpusBases/T1R19/Dimension.lean` | hand-written | `finrank_SX_le`, `finiteDimensional_SX` |
| `Paper60/OpusBases/T1R19/Hecke.lean` | hand-written | `T3X`, spans, `T3X_plus`, `T3X_minus`, `cusp_tests` |
| `companions/ogg-port/CheckTable1Row19.lean` | hand-written | `table1_row19_hecke_tests`, `table1_row19_full_aut` |
| `certificates/opusbases/t1r19/generate.py` | generator | writes `MinusData.lean` and `Samples.lean` |
| `certificates/opusbases/t1r19/check.sage` | cross-check | Sage's Hecke polynomials; not a premise |

The Paper60 modules are not imported from `Paper60.lean` yet. `replay.sh` builds only `Paper60`, so the integrator must
add `import Paper60.OpusBases.T1R19.Hecke` before the companion audit can compile `CheckTable1Row19`.

### MD5

```
a602851a295e172ce5e365c218d59b46  Paper60/OpusBases/T1R19/MinusData.lean   (generated)
d15fc5cc154594f1c079e6cf87571ea3  Paper60/OpusBases/T1R19/Samples.lean     (generated)
68833158dad7fbc5e21a5e6976a058a2  certificates/opusbases/t1r19/generate.py
```

## Replay

Run from `lean/`. Use a memory cap on every Lean call, as in the worker instructions.

```bash
python3 -B certificates/opusbases/t1r19/generate.py     # rewrites MinusData.lean, Samples.lean byte for byte
md5sum Paper60/OpusBases/T1R19/MinusData.lean Paper60/OpusBases/T1R19/Samples.lean
lake build Paper60.OpusBases.T1R19.Hecke
for m in MinusData Samples Forms Dimension Hecke; do lake env leanchecker -v Paper60.OpusBases.T1R19.$m; done
```

For the companion, follow `companions/ogg-port/replay.sh` and `audit.py`. `CheckTable1Row19` imports
`CheckOpusFourRemaining`. That module's companion closure has 47 `Check*` modules, and `CheckAnalyticHecke` needs the
13 `companions/gonality` modules from `verify.sh`.

## Checks run (20 December 2026)

- `lake build Paper60.OpusBases.T1R19.Hecke` succeeds, with no warnings in the new modules. `#print axioms` gives the
  three standard axioms for every listed declaration.
- `lake env leanchecker -v` exits 0 on MinusData, Samples, Forms, Dimension and Hecke.
- The companion was compiled in the environment of `replay.sh`, with outputs in `lean/.lake/claude-t1r19/companion/`:
  - `LEAN_PATH` = that directory, then `~/paper60-replay/flt/.lake/paper60-flt/lib/lean`, then the worktree's
    `lake env` path.
  - The 13 gonality modules and the 47 `Check*` modules of the closure were compiled first, then `CheckTable1Row19`.
  - Both `#print axioms` lines report `[propext, Classical.choice, Quot.sound]`.
  - `leanchecker -v CheckTable1Row19` exits 0.
- The generator was rerun after the generated files were removed. Both files came back byte-identical (MD5 above).
- No `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or `extern` occurs in the new files.
