# Full automorphism groups of X₀(48) and X₀(72)

The paper cites Kenku–Momose for the automorphism groups of the curves X₀(N) (§8, list a)). These
two cases are proved here for the compact analytic curves. They are also the bases of the Table 1
rows 21, 22 (level 48) and 33 (level 72), which are double covers of X₀(48) and X₀(72).

| File | Result |
|---|---|
| [Level72](Level72.lean) | `Paper60.X0Aut.X0_72_full_aut`: genus 5, exactly 96 automorphisms, all modular. `card_modular_top` computes the modular count of X₀(N) from normalizer-lean's index formula |
| [L48Six0](L48Six0.lean) | The elliptic normalizer element (1/√48)(12 −1; 48 0) induces an automorphism of X₀(48) of order 6 with a fixed point (port of `L48Six` from row 24) |
| [Level48](Level48.lean) | `Paper60.X0Aut.X0_48_full_aut`: genus 3, exactly 48 automorphisms, all modular |

Both proofs follow the Table 1 proofs of rows 24 and 35:
- The Hurwitz gap gives |Aut| = 84(g − 1) or |Aut| ≤ 48(g − 1).
- Divisibility by the modular count M leaves |Aut| ∈ {M, 2M}, with 2M = 48(g − 1).
- If |Aut| = 48(g − 1), the quotient has signature (0; 2, 3, 8). A modular automorphism of order 6 with a fixed point contradicts this:
  - at level 72 it is the parabolic element (1 0; 12 1), fixing the cusp 0;
  - at level 48 it is the elliptic element above.

Replay from `lean/`: `lake build Paper60.X0Aut.Level48 Paper60.X0Aut.Level72`, then
`lake env leanchecker` on `L48Six0`, `Level72` and `Level48`. `#print axioms` gives only `propext`,
`Classical.choice` and `Quot.sound`.

## Arithmetic comparison and the open base

[The arithmetic Fourier fields at 48 and 72](../../companions/ogg-port/CheckX0Bases.lean)
have the same genera and full orders. [Level96](Level96.lean) gives 64 modular automorphisms
of X₀(96). Its full order belongs to {64, 128, 192, 320, 384}. Proving an upper bound
strictly below 128 closes [Table 1 row 37](../../companions/ogg-port/CheckRow96.lean).
