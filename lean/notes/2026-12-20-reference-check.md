# Paper 60: Lean references vs. the December manuscript (71261d1)

Read-only audit by a Claude Opus 5.5 worker on 20 December 2026, checked in part by the integrator: the swap of Table 1 rows 34 and 35 was confirmed against `main.tex` and `vendor/normalizer-lean/NormalizerDelta/Table1.lean`. The fixes are recorded in [the integration note](2026-12-20-lists-integration.md).

Audit date 2026-12-20. Read-only.

- Manuscript: `/home/fnajman/overleaf_automorphisms_X1/main.tex` at HEAD `71261d1` (clean working tree, committed 2026-12-20 09:59). Numbering for `84af192` is identical.
- Lean: `/home/fnajman/paper60-work/lists/lean` at HEAD `45a0d57`. The working tree has 14 uncommitted modifications, including `certificates/eighttrace/inert/CorollaryOrderInputs.lean`. I read the working-tree files.
- LaTeX was not run. All numbers below were computed by parsing `main.tex` with a script, and the key items were checked by hand.

## (a) Numbering map of 71261d1

### Counter logic

- `\newtheorem{theorem}{Theorem}[section]` sets up one counter, reset at each `\section`.
- `lemma`, `proposition`, `corollary`, `remark` and `definition` are `\sharedtheorem` environments. Each is an `aliascnt` alias of `theorem`, so all of them share the theorem counter. `remark` and `definition` use the definition style, which changes the typesetting but not the counter. No `definition` environment is used.
- No starred theorem environments are used.
- `\subsection` does not reset the counter. The subsections (6.1, 6.2, 8.1, 8.2) have their own numbers. "8.1" therefore names both a subsection and Remark 8.1.
- `\numberwithin{equation}{section}` gives equations a separate counter, numbered (S.n). The `(CM)` display is `\tag`ged, so it does not increment the counter. Every `align*` and `$$…$$` is unnumbered.
- The tables are numbered 1 and 2. The tabular inside Remark 8.3 is a `center` environment, not a float, so it is unnumbered.
- I hand-checked §3 (L, P, L, C, P → 3.1–3.5), §6 (the counter is not reset at subsection 6.2, so it runs 6.1–6.10), §8 (Rem 8.1 in subsection 8.1, Lem 8.2 and Rem 8.3 in subsection 8.2) and §10 (L, P, L, C, T, C, R → 10.1–10.7).
- **Residual uncertainty:** none in the counter logic. The `aliascnt` + `amsthm` idiom is standard. The only assumption is that the document compiles as written.

### Map

| No. | Env | Label | Start of statement |
|---|---|---|---|
| 1.1 | Theorem | main_theorem | Let N be a positive integer and Δ ∋ −1 with g(X_Δ(N)) ≥ 2. Every automorphism of X_Δ(N) (over Q̄) is modular, except for the 5 curves X0(37), X0(63), X0(108), X_Δ37(37), X_Δ63(63); X_Δ63(63) has genus 9 and 96 automorphisms, 48 modular. |
| 1.2 | Corollary | cor:X1 | Let N=13 or N≥16 (the N with g(X1(N))≥2). Aut(X1(N)_Q̄)=⟨⟨d⟩, w_Q⟩, of order 2^{ω(N)}φ(N)/2; every automorphism normalizes the diamonds and induces an automorphism of X0(N). |
| 1.3 | Corollary | cor:sqfree | N square-free, g ≥ 2: every automorphism modular unless N=37 and Δ=(Z/37)^× or Δ37. |
| 3.1 | Lemma | lem:twist | f non-CM, h newform: a) ρ_f\|_L ≃ ρ_h\|_L iff h = f⊗ψ, ψ trivial on Gal(Q̄/L); b) if h=f⊗ψ and N_f,N_h \| N then cond(ψ) \| N. |
| 3.2 | Proposition | prop:tate | On J^ncm: a) u^σ=u for σ∈Gal(Q̄/K); b) ⟨d⟩u⟨d⟩⁻¹=u^σ, σ lift of σ_{d²}; c) T_ℓ u = u^σ T_ℓ, σ lift of σ_ℓ. |
| 3.3 | Lemma | lem:faithful | v≠1 acting trivially on A ⊆ Pic⁰(X) ⇒ dim A ≤ (g+1)/2. |
| 3.4 | Corollary | cor:field | If (CM) holds, every u is defined over K and ⟨d⟩u⟨d⟩⁻¹ = u^{σ_{d²}} for all d. |
| 3.5 | Proposition | prop:ES | If (CM), T_ℓ∘u = u^{σ_ℓ}∘T_ℓ in End(J_Δ(N)_Q̄), ℓ∤N. |
| (4.1) | equation | eq:corr | correspondence identity T_ℓ(uP)=u^σ(T_ℓ(P)) |
| 4.1 | Proposition | prop:corr | ℓ∤N and a) (CM) & S_ℓ>(ℓ+1)², or b) S^ncm−S^cm>(ℓ+1)², or c) (CM) & gon>2(ℓ+1) ⇒ correspondence identity. |
| 4.2 | Theorem | thm:abramovich | Abramovich: gon_C X_Γ ≥ 7D/800. |
| (4.2) | equation | eq:gonality | gon_C X_Δ(N) ≥ (7/800)ψ(N) i_Δ |
| 5.1 | Lemma | lem:orbifold | u modular iff u maps cusps to cusps and e(uP)=e(P) for all non-cuspidal P. |
| 5.2 | Lemma | lem:lift | Δ⊆Δ', π∘u = ū∘π ⇒ (u modular ⇔ ū modular). |
| 5.3 | Lemma | lem:cusps | correspondence identity at ℓ ⇒ u maps cusps to cusps. |
| 5.4 | Lemma | lem:ramification | Z for Γ_Δ(N)∩Γ0(ℓ): a) (π1,π2) birational onto image; b) e(P) = max ramification of π1 over P. |
| 5.5 | Lemma | lem:elliptic | correspondence identity ⇒ e(uP)=e(P). |
| 5.6 | Theorem | thm:criterion | If a), b) or c) of Prop 4.1 holds for some ℓ∤N, every automorphism is modular. |
| 5.7 | Remark | – | For N ≥ 4, Γ̄1(N) torsion-free; Lemmas 5.4, 5.5 not needed for X1(N). |
| 6.1 | Proposition | prop:hecke | Hecke character ξ of F ⇒ f_ξ newform in S2(D·N(f),χ); every CM newform is f_ξ for exactly one ξ. |
| 6.2 | Lemma | lem:count | Number of Hecke characters with conductor f and given ω is h(−D)∏e_p (D>4), ≤ for D∈{3,4}. |
| 6.3 | Proposition | prop:cm_count | dim S2(N,χ)^cm ≤ B(χ); equality of the D-term for D>4. |
| 6.4 | Lemma | lem:PN | 2M(N) < g(X0(N))−1 ⇒ (CM) for every Δ. |
| 6.5 | Lemma | lem:classnumber | h(−D) ≤ √D(log D+2)/π. |
| (6.1) | equation | eq:MN | M(N) bound |
| 6.6 | Lemma | lem:kappa | κ(q,e) ≤ U(q,e) … |
| 6.7 | Lemma | lem:theta | θ(q,e)<1 and ≤ θ(q,1) for q ≥ 11. |
| 6.8 | Proposition | prop:finite | 𝒮 = {N: G(N) ≥ 1} finite, 2 370 285 elements, max 266 378 112 000. |
| 6.9 | Proposition | prop:exact | Lemma 6.4's assumption holds for all N>200 except 3 square-free {213,285,429} and 55 listed values (58 total). |
| (6.2) | equation | eq:perdelta | per-Δ inequality |
| 6.10 | Proposition | prop:perdelta | At the 55 levels, (6.2) holds for i_Δ≥2 except 63 subgroups at 26 levels. |
| 7.1 | Proposition | prop:scans | Scan verifies Prop 4.1 in cases a) 200<N≤500…, b) 22 levels with i_Δ≤4, c) 113 levels with Δ full. |
| 7.2 | Lemma | lem:gonality | a) ℓ≥13 ⇒ 7ψ(N)>1600(ℓ+1); b) N>500 …; c) 200<N≤500, N≠210 ⇒ 7ψ(N)>400(ℓ+1). |
| 7.3 | Remark | – | NajmanGonality Thm 1.2 reduces the 113 levels of Prop 7.1 c) to 19. |
| 8.1 | Remark | rem:klein | X_Δ(49) ≅ X(7), X_Δ(50) Bring's curve, 168/120 modular automorphisms. |
| 8.2 | Lemma | lem:descent | Descent criterion a) Hom(J^H,A)=0 or b) \|H\|=2 & 2 dim S<g−1 ⇒ H normal; modularity descends. |
| 8.3 | Remark | rem:hurwitz | For 10 curves of Table 1, Hurwitz/Riemann–Hurwitz argument replaces the computations. |
| 9.1 | Proposition | prop:63 | X=X_Δ63(63), Y=X0(63): g(X)=9, X→Y étale, δ central, Aut(X)/⟨δ⟩ ≅ Aut(Y) ≅ S4×Z/2, #Aut(X)=96, 48 modular. |
| 9.2 | Remark | rem:lift | If ū on X0(N) lifts to u, u modular ⇔ ū modular (Lem 5.2); non-modular auts of X0(63) lift only to X0(63), X_Δ63(63); those of X0(108) to no proper Δ. |
| 9.3 | Remark | rem:momose | Errors in Momose: class (0_i)−(0_1) on X_Δ37(37) has order 21, not 7; ⟨diamonds, w_p⟩ not in Aut when w_p doesn't normalize (first at N=65). |
| 10.1 | Lemma | lem:shape | Shape of elements of Nor(Γ_Δ(N)) for h'_Δ \| h, h² \| N. |
| 10.2 | Proposition | prop:normalizer | Every element of Nor is (1/√e)[[ae, b/h_Δ],[Nc/h_Δ, de]], e ∥ n_Δ. |
| 10.3 | Lemma | lem:conj | Conjugation formulas for W x W⁻¹. |
| 10.4 | Corollary | cor:order | g≥2, not exceptional, h_Δ=h(N) ⇒ Nor ⊆ Nor(Γ0(N)), #Aut = i_Δ s_Δ; if 4∤N, 9∤N then s_Δ = #{Q∥N: ι_Q(Δ)=Δ}. |
| 10.5 | Theorem | thm:normalizer | Explicit Nor(Γ_Δ(N)) via h'_Δ, S_Δ; index = i_Δ ψ(N)/ψ(n'_Δ) #S_Δ. |
| 10.6 | Corollary | cor:aut | g≥2, not exceptional ⇒ #Aut = i_Δ ψ(N)/ψ(n'_Δ) #S_Δ. |
| 10.7 | Remark | rem:XM | X_Δ(N) ≅ X1(M,N/M), X(M) for N=M²; #Aut X(M) = #PSL2(Z/M) for M≥7. |
| Table 1 | table | table:small | 42 intermediate curves N≤200 left by the scan (20 rows in the left half + 22 in the right half). |
| Table 2 | table | table:order | 28 curves N≤200 whose normalizer ⊄ Nor(Γ0(N)) (14 + 14). |

Sections: 1 Intro (plus the unnumbered subsection AI disclosure), 2 Notation, 3 Tate module, 4 Correspondences, 5 Cusps/elliptic points, 6 CM part (6.1 Hecke characters, 6.2 Uniform bound), 7 N>200, 8 N≤200 (8.1 Explicit models, 8.2 Descent), 9 Exceptional curves, 10 Order, 11 Tables.

§8 lists: (a) 37 curves X0(N), N ∈ {22,…,144}. (b) 8 curves X1(N), N ∈ {13,16,18,20,21,22,24,30}. (c) the 42 curves of Table 1. 37 + 8 + 42 = 87.

### Changes from 395e542 (the revision most docs cite)

I recomputed the numbering for every one of the 27 revisions.

| Item | 395e542 | 71261d1 |
|---|---|---|
| §5 lemmas | 5.1 lem:iterate, 5.2 lem:decomp, 5.3 lem:cusps, 5.4 lem:descending, 5.5 lem:elliptic | 5.1 lem:orbifold, 5.2 lem:lift, 5.3 lem:cusps, 5.4 lem:ramification, 5.5 lem:elliptic |
| Theorem 5.6 and Remark 5.7 | unchanged | unchanged |
| Remark 8.3 (rem:hurwitz) | absent | new |
| §10 | 10.1 lem:span, 10.2 lem:tree, 10.3 prop:normalizer, 10.4 lem:conj, 10.5 cor:order, 10.6 thm:normalizer, 10.7 cor:aut, 10.8 rem:XM | 10.1 lem:shape, 10.2 prop:normalizer, 10.3 lem:conj, 10.4 cor:order, 10.5 thm:normalizer, 10.6 cor:aut, 10.7 rem:XM |

- All other numbers are unchanged.
- "Theorem 5.7" did not exist in any revision. `thm:criterion` is 5.4 before `22e7c0f` and 5.6 from `22e7c0f` onwards, and 5.7 is always a Remark.

## (b) References and verdicts

### Top-level docs

| file:line | Reference (quoted/abridged) | Verdict | Comment |
|---|---|---|---|
| README.md:3 | "working manuscript revision is `395e542`, which adds Remark 7.3" | MATCH (Rem 7.3) / STALE pointer | Remark 7.3 is the gonality remark in both revisions. The working manuscript is now 71261d1. |
| README.md:6,7,11 | "Section 8 …", "three §8 lists" | MATCH | |
| README.md:10; HANDOFF:21; STATUS:3 | "Proposition 4.1 … §5 modularity criterion" | MATCH | Prop 4.1 = prop:corr; §5 ends with Thm 5.6. |
| README.md:12; HANDOFF:43; AGENTS:12 | "Lemma 3.1(b) … finite-intersection formula" | MATCH | Lemma 3.1 b) is the conductor statement. |
| README.md:14; HANDOFF:45; AGENTS:12 | "Lemma 3.1(a)" | MATCH | |
| README.md:16; HANDOFF:49 | "§§3–5" | MATCH | |
| README.md:17,18,19; HANDOFF:47,53,55,59 | "Section 8(a)", "Table 1 covers/orders", "Table 2 orders" | MATCH | Row numbers are zero-based Lean indices; see the Table 1 note below. |
| README.md:23; HANDOFF:73; AGENTS:15; STATUS:15 | "Propositions 6.1 and 6.3" | MATCH | prop:hecke, prop:cm_count. |
| README.md:23 | "the Section 7 CM bound" | MATCH (loose) | The uniform CM bound is §6 (Prop 6.9), applied in §7. |
| README.md:25; HANDOFF:75 | "Section 7 for every level above 200" | MATCH | |
| README.md:26; AGENTS:9; HANDOFF:13; STATUS:10,61,66 | "Remark 9.3" (order 21 at level 37) | MATCH | rem:momose. |
| README.md:49; STATUS:22 | "Table 1 and Table 2 dependency closure"; "All 42 Table 1 … 28 Table 2" | MATCH | 42 and 28 rows, verified. |
| HANDOFF:3 | "working manuscript `395e542`" | STALE pointer | Not a numbering error for the items HANDOFF cites, which are unchanged between the two revisions. |
| HANDOFF:5; STATUS:9 | "Theorem 1.1 … Proposition 9.1 (unramified double cover, central diamond, two lifts, S4×C2, counts)", "§9" | MATCH | |
| HANDOFF:9 | "§8(a) 30/37, Table 1 35/42, 73 of 87" | MATCH | 37/42/87 are correct; 30 + 8 + 35 = 73. |
| HANDOFF:68; STATUS:12 | "Corollary 3.4 … Proposition 3.5" (descent, diamond conjugation, Hecke identity under CM) | MATCH | The CM hypothesis is on the cusp space; see below. |
| HANDOFF:75; AGENTS:15 | "58 exceptions of Proposition 6.9" | MATCH | 3 + 55 = 58. |
| HANDOFF:76 | "eight explicit X₁ cases in §8(b)" | MATCH | |
| HANDOFF:111 | "Both parts of Lemma 3.1 and all of Proposition 4.1" | MATCH | |
| HANDOFF:114 | "58 exceptions", "1,362" | MATCH | |
| AGENTS:14 | "Section 8 reduces the analytic Theorem 1.1 to 90 pairs" | MATCH | |
| AGENTS:17 | "§8(a) and both tables" | MATCH | |
| STATUS:5 | "Theorem 1.1 over the algebraic closure of ℚ, together with the corollaries" | MATCH | |
| STATUS:11 | "§3 … Lemma 3.1(a) … Lemma 3.1(b)" | MATCH | |
| STATUS:13 | "§4 … All three parts of Proposition 4.1 … Part (b) … The CM bound in (a) and (c)" | MATCH | Part letters agree with the manuscript. |
| STATUS:14 | "§5, modularity criterion … under (a), (b) or (c)" | MATCH | Thm 5.6. |
| STATUS:15 | "scans in 6.8 and 6.9" | MATCH | prop:finite, prop:exact. |
| STATUS:16–19 | "§7 levels above 200", "§8 specialization", "§8 levels 13–200 … 1,449", "§8(a) … All 37" | MATCH | |
| STATUS:20 | "Corollary 1.2 … orders 12, 8, 12, 16, 24, 20, 16 and 32" (X1 at 13,16,18,20,21,22,24,30) | MATCH | Equal to 2^ω(N)φ(N)/2. Not a numbering issue: "57 exact orders among 87" disagrees with HANDOFF:19 (64 of 87) and with STATUS:19+22 (25 + 8 + 31 = 64). |
| STATUS:21 | "Full level, `rem:XM` … SL₂(ℤ/Mℤ) modulo the two signs, M ≥ 7" | MATCH | Label only; it is Remark 10.7 in 71261d1 and 10.8 in 395e542. |
| STATUS:22 | "§§10–11, normalizers and tables" | MATCH | |
| STATUS:105,107 | "Table 1 … indices 0, …, 33–36 …"; "Rows 33–34 have orders 48 and 96" | MATCH for Lean indices / **MISMATCH vs printed order** | The Lean table swaps printed rows 34 and 35 (see below). Printed (zero-based) row 34 is X_Δ(72), Δ=⟨±1,47,37⟩ with 192 automorphisms; the order-96 curve ⟨±1,47⟩ is printed row 35. |
| **STATUS:113** | "normalizing the modular group preserves the cusps, so **Theorem 5.7** gives self-normalization" | **MISMATCH** | No Theorem 5.7 exists (5.7 is a Remark, in every revision). The fact used (an automorphism preserving cusps and elliptic orders is modular) is **Lemma 5.1** (lem:orbifold) in 71261d1; in 395e542 it appears only inside the proof of Thm 5.6. The cited `Paper60/X0Aut/Cusps96.lean:8` repeats "Theorem 5.7". |

### Notes dated 2026-12-19 and 2026-12-20

| file:line | Reference | Verdict | Comment |
|---|---|---|---|
| 2026-12-20-corollaries.md:3 | "numbering follows the December 20 manuscript (Overleaf revision `71261d1`)" | MATCH | |
| …corollaries.md:1,41 | "Theorem 1.1 and the five corollaries" | MATCH | The manuscript has exactly five corollaries: 1.2, 1.3, 3.4, 10.4, 10.6. |
| …corollaries.md:10–11 | Theorem 1.1 → `classification`, `arithmetic ι` (genus 9, 96/48/48 at level 63) | MATCH | |
| …corollaries.md:12 | Corollary 1.2 → `genus_x1_fourier_iff`, `corollary12` | MATCH | |
| …corollaries.md:13 | Corollary 1.3 → `corollary13` | MATCH | |
| …corollaries.md:14,22 | Corollary 3.4 → `corollary34`; "assumes 2·finrank cmSubspaceDelta < g − 1" | MATCH (with a caveat) | See the statement comparison below. |
| …corollaries.md:15 | Corollary 10.4 → `corollary104` | MATCH | cor:order is 10.4 in 71261d1 (10.5 in 395e542). |
| …corollaries.md:16 | Corollary 10.6 → `corollary106` | MATCH | cor:aut is 10.6 in 71261d1. In 395e542, 10.6 was thm:normalizer. |
| …corollaries.md:30–33 | "Corollary 1.2 and the exclusion of other lifts at 63 and 108 in Remark 9.2 … `remark92_fourier`" | MATCH | |
| …corollaries.md:36–39 | "CorollaryOrderInputs checks all 23 remaining pairs at revision `40aa386` … `table_match` … `Scan.corollary_orders`" | MATCH for committed HEAD; differs from working tree | Not a numbering issue. The uncommitted working-tree file uses `Scan.remainingOrders_eq_nil` instead. |
| 2026-12-20-x84.md:4 | "ordinary level 84 case of … §8(a), manuscript 395e542" | MATCH | The §8(a) list is unchanged; zero-based index 30 = 84. |
| 2026-12-20-x120.md:1,13; x69.md:1,13 | "Table 1, index 38" (X_Δ(120), ⟨−1,7,71,61⟩, g 33, 64); "index 32" (X_Δ(69), ⟨−1,44⟩, g 13, 8) | MATCH | Same in Lean and printed order. |
| 2026-12-20-complete-traces.md:1; seven.md:1 | "Section 8 traces", "Section 8 at 7" | MATCH | |
| 2026-12-19-w2-integration.md:57 | "§8(a): indices 4, 6, 23, 24 and 31 (levels 29, 31, 60, 61, 96), 30/37" | MATCH | |
| w2:111,132,153,349 | §8(a) index 15 (43), 8 (34), 22 (57), 30 (84) | MATCH | |
| w2:59,156,246,262,284,312,374,414,447 | Table 1 rows 3 (25), 4/5 (26), 9 (31), 12 (36), 19 (44), 27 (54), 29 (60), 32 (69), 37 (96), 38 (120) with Δ, genus, order | MATCH | Checked against the printed table; the index equals the printed position for all of these. |
| w2-lists.patch:86 | "Zero-based indices in the 37 ordinary curves of §8(a)" | MATCH | |
| w2-lists.patch:187–188 | `table1_row34…`, `table1_row35…` | MATCH for Lean indices | Rows 34 and 35 are swapped relative to print. |

### Lean sources in scope

| file:line | Name / docstring | Verdict | Comment |
|---|---|---|---|
| certificates/eighttrace/inert/Paper60Corollaries.lean:3–7 | "The five corollaries … Numbering as in the December 20 manuscript … For 3.4 the CM bound is stated on the cusp space" | MATCH | |
| Paper60Corollaries.lean:14 | `open … ClaudeWork.Corollary105` | **MISMATCH (legacy name)** | `Paper60/ClaudeWork/Corollary105.lean` formalizes cor:order and calls it "Corollary 10.5 of Hexagon 2611.00443v1". cor:order is **Corollary 10.4** in 71261d1. The preprint's numbering is UNVERIFIED; 10.5 matches revisions 198c15b–395e542. |
| Paper60Corollaries.lean:22,26,32,38,49,59 | `genus_x1_fourier_iff`, `corollary12`, `corollary13`, `corollary34`, `corollary104`, `corollary106` | MATCH | Statements are compared below. |
| inert/CorollariesAfterTraces.lean:66,83 | "Corollary 1.2 on the analytic curve" / "on the Fourier field" | MATCH | |
| CorollariesAfterTraces.lean:88–90 | "Remark 9.2 for the arithmetic function fields" `remark92_fourier` | MATCH | |
| inert/CorollaryOrderInputs.lean:15,19 | "Theorem 1.1" `classification`, `arithmetic` | MATCH | |
| inert/SectionEightOrdersAfterTraces.lean:4,18,22 | "Section 8 order lists", `theorem11_iff_orders_after_traces`, `analyticTheorem11_of_empty_orders` | MATCH | |
| replay/CorollaryAudit.lean:3–28 | "Theorem 1.1 and its consequences", the 11 checks | MATCH | |
| companions/gonality/CorollaryX1Genus.lean:4,26,41 | "exact level range of Corollary 1.2", `genus_x1_iff`, `corollary12_analytic` | MATCH | |
| gonality/CorollaryX1Fourier.lean:5,77,99 | "Corollary 1.2 on the Fourier field", "All four assertions of Corollary 1.2" | MATCH | The four assertions are order, generation, normality of the diamonds and descent to X0(N). |
| gonality/CorollaryFourierDescent.lean:11 | "genus zero and one targets in Corollary 1.2" | MATCH | For example, X0(13) has genus 0. |
| gonality/CorollaryOrders.lean:7–8 | "numbering follows the December 20 manuscript. The earlier analytic version … `corollary_10_5`" | MATCH (acknowledged legacy) | |
| CorollaryOrders.lean:3,18,68,72 | `import Paper60.ClaudeWork.Corollary105`, `corollary_10_5`, `corollary_10_5_descends_modular` | **MISMATCH (legacy name)** | Should be 10.4 in 71261d1. |
| CorollaryOrders.lean:30,41,57,77 | "Corollary 1.3", "Corollary 3.4", "Corollary 10.4 in the current manuscript", "Corollary 10.6" | MATCH | |
| companions/ogg-port/CheckProposition91.lean:5,46,48 | "Proposition 9.1 …", `proposition91` | MATCH | The Lean statement is a superset: genera 9 and 5, degree 2, unramified, δ of order 2 and central, kernel ⟨δ⟩, surjective restriction, 2 lifts each, quotient ≅ Aut(Y) ≅ S4×C2, 96/48 and modular counts 48/48, 24/24. It is the Fourier-field version; the manuscript's Lean paragraph describes the analytic one. |
| ogg-port/CheckFiveArithmetic.lean:3,41,73 | "existence direction of Theorem 1.1", `five_counts` (37⊤: g2, 4/2/2; 37Δ: g4, 12/6/6; 63⊤: g5, 48/24/24; 63Δ: g9, 96/48/48; 108⊤: g10, 216/108/108), `fourierTheorem11_iff` | MATCH | Agrees with §10's "4, 48, 216, 12, 96 automorphisms, of which 2, 24, 108, 6, 48 are modular". |
| Paper60/MainStatement.lean:5,18,23 | "complex-analytic formulation of Theorem 1.1 of Hexagon 2611.00443v1", `AnalyticTheorem11` | MATCH | Theorem 1.1 has the same number and statement in all revisions. Setting: compact Riemann surface; the comparison with Q̄ is "a separate obligation". The cited preprint is not 71261d1. |
| ogg-port/CheckCorollary34.lean:7,161,190; CheckCorollary34Hecke.lean:8,43,99,138 | "Corollary 3.4 on the arithmetic Fourier field", "Parts (a) and (b) of Proposition 3.2", "Proposition 3.5" | MATCH | |
| ogg-port/CheckConductorDescent.lean:5,42,68–70,90–92,116–118 | Lemma 3.1(b), `fourierAut_corollary34`, `markedAnalyticHeckePicard_proposition35`, `analyticHeckePicard_proposition35` | MATCH | |
| CheckGaloisHecke.lean:5,84,126–129; CheckGaloisSquares:36; CheckNonCMTwistBlocks:9,148,167,377; CheckWeightedTrace:118 | Prop 3.2(c) `intermediateHeckeTate_proposition32c`; 3.2(b); 3.2(a,b) | MATCH | Part letters are correct: (b) is diamonds/squares, (c) is Hecke. |
| CheckRealTwistRestriction:4,133; CheckConductorFricke:5,90,129; CheckConductorLocalize:5,50 | Lemma 3.1(a) / 3.1(b) | MATCH | |
| CheckPositiveProposition:52,65–67,94–96; CheckIntersectionApplications:55,71,80; CheckConductorDescentLifts:3,51,69,84,97; CheckAllLevelsLifts:75,100,111; CheckSquarefreeGonality:56–58; CheckMarkedCorrespondence:6,115,142; CheckClassicalCMTrace:4,127 | `proposition41{,a,b,c}` and variants | MATCH | Checked the hypotheses: (a) smallCM ∧ (ℓ+1)²<S_ℓ; (b) (ℓ+1)²<S^ncm−S^cm; (c) smallCM ∧ 2(ℓ+1)<gon. smallCM is 2·dim_cm+1<g, equivalent to 2g_cm<g−1. |
| CheckRibetComplete:27,48–50 | "Proposition 6.1", `proposition63` (cm ≤ actual ∧ dim ≤ B ∧ equality of the D-term for D>4) | MATCH | |
| CheckScanSmall:9; CheckScanPerDelta:5 | "small-level computation of Proposition 6.9", "subgroup test following Proposition 6.9" | MATCH (loose) | They refer to the computation in the proof of 6.9 and to eq. (6.2)/Prop 6.10. |
| CheckArithmeticCusps37:5,96; CheckArithmeticCuspsRational:5,181–182 | "Remark 9.3", `remark93`, `remark93_rational` (addOrderOf = 21) | MATCH (partial) | Only the order-21 claim is formalized; the w_p/N=65 part of Rem 9.3 is not. |
| CheckSectionEightOrdinary:7,17,23,29; CheckX0Bases:33,306; Check84:5,66–67 | §8(a) "all 37", zero-based index 30 = 84 | MATCH | |
| CheckSectionEightCoverage:8,19–20,56 | `section8b = {(13,12),(16,8),(18,12),(20,16),(21,24),(22,20),(24,16),(30,32)}`; "three lists of 37, 8 and 42"; count 87 | MATCH | |
| Check69:43,54; Check120:47,58; CheckRow16:15,25; CheckRow96:15,58; CheckRows48:14,45,76; CheckTable1Row19:27,33; CheckTable1Row32:28,34; CheckTableOneGeometric:50,61,72; CheckOpusFourHecke:18–202 | `table1_rowK_*` | MATCH for content | Each refers to `NormalizerLean.Table1.entries K`. The index agrees with the printed position for every K except 34 and 35. |
| CheckRows72.lean:5–6,13,39 | `table1_row33_*` (72⟨23,53⟩ g13 48), `table1_row34_genus_full_aut` (genus 25, order 96) | MATCH vs Lean table / **index ≠ printed row** | Lean entry 34 is 72⟨47⟩ (printed zero-based row 35). The file correctly says "zero-based Lean table". |
| CheckOpusFourBounds:34–76; CheckOpusFourOrders:25 | `Fin 42` / `Fin 28` tables | MATCH (counts) | |
| CheckTableOneGeometric:201; CheckFourierClassification:10; CheckFullLevel:55; CheckPositiveCriterion:102,122 | "Theorem 1.1", "§5 criterion … Proposition 4.1" | MATCH | |

### Tables and §8 lists (Lean data vs manuscript)

- **Table 1 has 42 rows: MATCH.** `vendor/normalizer-lean/NormalizerDelta/Table1.lean:105` has 42 entries. A script compared N, the generator list, i_Δ and the modular count (the second number for 12/6 and 96/48) for every entry. All of them agree as data.
  - **However**, Lean entries 34 and 35 are swapped relative to the printed order. Lean 34 = `row 72 47 1 1 4 96` and Lean 35 = `row 72 47 37 1 2 192`. The printed order (left column, then right column) has 72⟨47,37⟩ (i=2, 192) before 72⟨47⟩ (i=4, 96).
  - The printed order has been the same since the first draft `379ae4b`, so this is not a revision change.
  - This makes the docstring at Table1.lean:103, "The 42 rows of Table 1, in printed order", wrong for rows 34 and 35.
- **Table 2 has 28 rows: MATCH.** `Table2.lean:80` has 28 entries, and the {N, generators, i_Δ, #Aut} data agree.
  - The Lean order is "by level and generator" (stated in the docstring), so Lean indices 18↔19 (175⟨6⟩/175⟨11⟩) and 23↔24 (200⟨9⟩/200⟨9,11⟩) differ from the printed order. This is documented, not an error.
  - Neither Lean table records the genus or the i_Δ s_Δ column; those columns were not checked.
- **§8(a), 37 ordinary X0(N): MATCH.** `Paper60/X0Batch/Section8a.lean:35–50`: `section8aLevels` is identical to the manuscript list, element by element and in order, with length 37. The file's header cites 395e542; the list is unchanged in 71261d1.
- **§8(b), 8 curves: MATCH.** The levels {13,16,18,20,21,22,24,30} agree, and the orders equal 2^ω(N)φ(N)/2.

### Lean statements of the key declarations vs. the manuscript

All seven are in `Paper60.OggPort.Corollaries` or `Paper60.OggPort`. Notation: `Qb` = AlgebraicClosure ℚ; `Fa N Δ` = `xHFunctionFieldBar N Δ` (Fourier function field over Q̄); `Ga N Δ` = its Q̄-automorphisms.

1. **`genus_x1_iff`** (gonality/CorollaryX1Genus.lean:26): `2 ≤ Analytic.genus (gammaDelta N (pmOne N)) ↔ N = 13 ∨ 16 ≤ N`.
   - Manuscript: the parenthetical in Cor 1.2, "(these are the N with g(X1(N)) ≥ 2)". **MATCH.**
   - The setting is the analytic genus; `genus_x1_fourier_iff` (Paper60Corollaries:22) transports it to `genusFF`.
2. **`corollary12`** (Paper60Corollaries:26): for `N = 13 ∨ 16 ≤ N` and an embedding ι, it gives `FourierX1Conclusion N ι hn`. Its fields are:
   - `card_aut = 2^#primeFactors N · (φ(N)/2)`;
   - the arithmetic diamonds form a normal subgroup;
   - an Atkin–Lehner system exists, and for **every** system the diamonds together with the w_Q generate ⊤;
   - every a is Fourier-modular and has a unique modular b on `Fa N ⊤` with `a∘forget = forget∘b`.

   Cor 1.2 says Aut = ⟨⟨d⟩, w_Q⟩, the order is 2^ω(N)φ(N)/2, and every automorphism normalizes the diamonds and induces an automorphism of X0(N). **MATCH.** Differences:
   - The Lean group is Aut of the Fourier function field, not of the moduli curve X1(N)_Q̄; the docs say the marked-moduli comparison is open.
   - Modularity is defined through the chosen embedding ι.
   - φ(N)/2 uses ℕ division, which is exact for N ≥ 3.
   - It is unconditional: it uses `corollary12_fourier_complete`, not a classification hypothesis.
3. **`corollary13`** (Paper60Corollaries:32): `Squarefree N`, `-1 ∈ Δ`, `2 ≤ genusFF` ⊢ `(∃ a, ¬IsFourierModular N Δ ι a) ↔ N = 37 ∧ (Δ ≅ ⊤ ∨ Δ ≅ delta37)`.
   - Cor 1.3 states only the "⇒" direction ("modular unless …"). The Lean statement is an iff, which is stronger. `-1 ∈ Δ` is the paper's standing assumption.
   - `delta37` = ⟨8⟩ ⊆ (Z/37)^×, of order 12 and index 3, contains −1, so it equals ⟨±8⟩. **MATCH.**
4. **`corollary34`** (Paper60Corollaries:38): for κ : ℚ(ζ_N) → Q̄ and `hcm : 2·finrank ℂ (cmSubspaceDelta N Δ) < genusFF − 1`, it gives, for every a:
   - `FourierAutDescendsToCyclotomic N κ Δ a`;
   - for every d, a σ with `levelCyclotomicCharacter σ = d²` exists, and for every such σ, `cyclotomicDiamondConj N Δ κ σ a = ⟨d⟩·a·⟨d⟩⁻¹`.

   Cor 3.4: under (CM), i.e. 2g_cm(Δ) < g_Δ − 1 with g_cm = dim J^cm, every u is defined over K and ⟨d⟩u⟨d⟩⁻¹ = u^{σ_{d²}}. **MATCH in shape. Discrepancies:**
   - (i) The hypothesis is on the cusp space (`cmSubspaceDelta` = Σ_{χ∈Δ^⊥} S2(N,χ)^cm), not on the geometric CM factor of the Jacobian. The manuscript identifies the two (proof of Lemma 6.4: g_cm(Δ) = Σ dim S2(N,χ)^cm), but Lean does not prove that comparison (STATUS:11–12 says so).
   - (ii) `cyclotomicDiamondConj σ a` is `⟨χ(σ)⟩ · (σ-conjugate of a on the Fourier/q-expansion model) · ⟨χ(σ)⟩⁻¹`, a diamond-twisted Galois action. Whether it equals the manuscript's u^σ on the moduli model, including the diamond sign convention (AGENTS:21 warns that the FLT diamond index differs by inversion), is claimed in STATUS:12 ("paper's normalization") but **UNVERIFIED** here.
   - (iii) There is no explicit g ≥ 2 hypothesis; it follows from `hcm`.
   - "Defined over K" is unaffected by the twist, because the twist is trivial on Gal(Q̄/K).
5. **`corollary104`** (Paper60Corollaries:49): `-1∈Δ`, `2 ≤ genusFF`, `¬IsExceptionalLevel`, `hDelta = hPart` ⊢ `NormG (GammaDeltaR) ≤ Norm0 N ∧ #Ga = Δ.index · sDelta ∧ (¬4∣N → ¬9∣N → sDelta = sIota) ∧ ∀ a, ∃! modular b on X0(N) compatible with a`.
   - Cor 10.4 (71261d1) has the same three claims. **MATCH.** Differences:
   - The normalizers are in SL₂(ℝ) rather than PSL₂(ℝ). This is equivalent, since −1 lies in both groups.
   - In the manuscript, the normalizer containment needs only h_Δ = h(N); Lean asks for genus ≥ 2 and non-exceptionality for all claims. This weakens that claim, but harmlessly: the unconditional version is `normG_GammaDeltaR_le_Norm0'`.
   - The unique descent is an added conclusion.
   - Lean imports this as `ClaudeWork.Corollary105.corollary_10_5`, which carries the old number.
6. **`corollary106`** (Paper60Corollaries:59): same hypotheses without h_Δ ⊢ `(#Ga : ℚ) = Δ.index · (psi N / psi (nStar N Δ)) · wStar N Δ`.
   - `nStar = N/hStar²`, where `hStar` is the largest h with h²∣N, d²≡1 (mod h) on Δ and U_h ⊆ Δ, i.e. h'_Δ.
   - `wStar` = #{Q ∥ n'_Δ : ι*_Q(Δ̄)=Δ̄} = #S_Δ. Cor 10.6 is the same formula. **MATCH.** In 395e542, 10.6 was Theorem thm:normalizer, so the name is right only for 71261d1.
7. **`remark92_fourier`** (CorollariesAfterTraces:90): N ∈ {63,108}, `-1∈Δ`, b a non-modular automorphism of `Fa N ⊤`, and a an automorphism of `Fa N Δ` with `a(forget f) = forget(b f)` ⊢ `Δ = ⊤ ∨ (N = 63 ∧ Δ ≅ delta63)`.
   - This is the second sentence of Remark 9.2. **MATCH.**
   - The first sentence (u modular ⇔ ū modular) is Lemma 5.2. It is used in the proof via `isModular_iff_of_descends`, not stated.
   - Setting: arithmetic function fields; "lift" means equality on the subfield coming from X0(N).
   - `delta63` is the kernel of χ_{−3}·χ_{−7} (= χ_21, even) pulled back to level 63, as in Thm 1.1.

## (c) Mismatches that matter most

1. **"Theorem 5.7" (STATUS.md:113, and `Paper60/X0Aut/Cusps96.lean:8`).** No Theorem 5.7 exists in 71261d1 or any earlier revision; 5.7 is a Remark.
   - The cited fact is **Lemma 5.1** (lem:orbifold) in 71261d1, and `thm:criterion` is **Theorem 5.6**.
   - The same wrong label "Theorem 5.7 (`thm:criterion`)" is repeated outside the requested scope. It appears in `Paper60/AutomorphismLiftingWork/{FreeLift,OrbifoldLift,CoveringLift,GermCover}.lean` and `Paper60/CMScanWork/MarkedIff.lean`. Their "Lemma 5.6 (lem:elliptic)" (`IndependentWork/GammaOneFree`) should be Lemma 5.5.
2. **Table 1 row order: Lean entries 34 and 35 are swapped relative to the printed table** (`vendor/normalizer-lean/NormalizerDelta/Table1.lean:103–147`, whose docstring claims "printed order").
   - As a result, `table1_row34_genus_full_aut` (order 96, Δ=⟨±1,47⟩) and "Rows 33–34 have orders 48 and 96" (STATUS:107) refer to printed rows 33 and **35**.
   - Printed row 34 (zero-based) is 72⟨±1,47,37⟩ with 192 automorphisms.
   - No other row is affected, and the data agree.
3. **Stale §10 numbering in names that the in-scope corollary files import:** `ClaudeWork.Corollary105`, `corollary_10_5`, `corollary_10_5_descends_modular` (CorollaryOrders.lean:3,18,68,72; Paper60Corollaries.lean:14). cor:order is **Corollary 10.4** in 71261d1.
   - The public names `corollary104` and `corollary106` are correct, and CorollaryOrders.lean:8 acknowledges the legacy name.
   - Outside the scope, with the same issue: "Theorem 10.6" (`Paper60/NormalizerOrder.lean:9,43`, `ClaudeWork/CorollaryX1.lean:27`) should be **Theorem 10.5**, and "Remark 10.8" (`IndependentWork/MixedLevel*`) should be **Remark 10.7**.
   - Also outside the scope: "Lemma 5.1/5.2/5.4" in `companions/gonality/HeckeIteration.lean` and `IndependentWork/{HeckeChainDecomposition,NonCMKernels,EllipticKernelCount}` name lemmas that were deleted in 71261d1 (lem:iterate, lem:decomp, lem:descending).
4. **Manuscript pointer.** README.md:3, HANDOFF.md:3, `Section8a.lean` and `companions/gonality/README.md` still cite `395e542` as the working manuscript, while the 2026-12-20 notes and the corollary files use 71261d1.
   - The items cited in README/HANDOFF have the same numbers in both revisions, so nothing there is wrong yet.
5. **Corollary 3.4 setting (not a number error).** The Lean `corollary34` puts (CM) on the cusp-space CM subspace and uses the diamond-twisted Galois conjugation on the Fourier model.
   - Equivalence with the manuscript's J^cm and u^{σ_{d²}} on the moduli model is not formalized; the normalization claim is UNVERIFIED.
   - The other corollaries are stated on Fourier function fields over Q̄ (or on compact Riemann surfaces), not on the moduli curves. The docs state this openly.

UNVERIFIED items:
- The numbering of the Hexagon preprint 2611.00443v1, cited by MainStatement.lean and Corollary105.lean.
- Whether the uncommitted working-tree Lean files build.
- The normalization equivalence in item 5.
