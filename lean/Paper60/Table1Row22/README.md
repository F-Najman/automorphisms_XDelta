# Table 1, zero-based row 22: level 48, Δ = ⟨−1, 25, 17, 31⟩ = ker (2/·)

X has genus 7 and 32 modular automorphisms. It is a double cover of X₀(48). The [FLT companion](../../companions/ogg-port/CheckRows48.lean) supplies the Tate realization and proves **full order 32** with every automorphism modular. `Paper60.Table1Row22.row22_of_frobenius_realization` uses
T₇ = 0 on δ = 1 and T₇ = −2 on δ = −1 (`T7X_plus`, `T7X_minus`), and the separation lemma
`Paper60.Table1Row21.Normality.commute_of_frobenius_equivariant` with ε = −δ.

The files and the replay commands are described with row 21, in [Table1Row21/README.md](../Table1Row21/README.md).
