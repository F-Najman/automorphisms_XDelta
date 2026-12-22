# Lean formalization of automorphisms of the modular curves X_Δ(N)

This is the Lean development for Filip Najman's *Automorphisms of the modular curves X_Δ(N)*. It includes the checked Paper 60 source package and the FLT comparison developed on the same Mathlib pin. Theorem and section numbers follow the manuscript revision `71261d1` (20 December 2026). Older notes and some declaration names use the numbering of revision `395e542`, which differs in §§5 and 10 (see the [reference check](notes/2026-12-20-reference-check.md)). [Preprint](https://hexagonmath.org/2611.00443v1)

**Theorem 1.1 and all five corollaries are proved** on the compact analytic curves and on the arithmetic Fourier function fields over the algebraic closure of ℚ, in the joint companion ([status](STATUS.md), [corollaries](notes/2026-12-20-corollaries.md)). The same results on the marked moduli curves over ℚ are in the [moduli companion](companions/moduli/README.md) (warm joint replay of 22 December; [record](notes/2026-12-22-moduli-integration.md)); the cold release replay of the frozen commit runs under `/data/fnajman/paper60-release-w3`.

- [Start here for the next assignment and replay checks](HANDOFF.md)
- [Theorem 1.1 and the five corollaries](notes/2026-12-20-corollaries.md) · [Shared lists, recount and the joint replay](notes/2026-12-20-lists-integration.md) · [Section 8 traces](notes/2026-12-20-complete-traces.md)
- [References checked against the manuscript revision `71261d1`](notes/2026-12-20-reference-check.md)
- [Section 8 and the remaining 170 pairs](notes/2026-12-16-individual-traces.md) · [61 sufficient trace jobs](certificates/eighttrace/trace-jobs.csv)
- [Section 8 CM bounds](notes/2026-12-16-section-eight-cm.md) · [Earlier 210-pair list](certificates/eightpairs/pairs.csv)
- [Modularity and the full order for every signed subgroup above 200](notes/2026-12-16-all-large-levels.md)
- [Earlier CM scan, §8 coverage and historical estimate](notes/2026-12-16-cm-scan.md)
- [Proposition 4.1, the common positive pairing and the §5 modularity criterion](notes/2026-12-16-positive-adjoints.md)
- [Levels 42, 56 and 96 and 54 of 87 exact orders in the three §8 lists](notes/2026-12-16-x0-42-56-integration.md)
- [Lemma 3.1(b), the finite-intersection formula and modularity above 200 outside the CM list](notes/2026-12-16-conductor-intersections.md)
- [Exact orders at 98, 128 and 162, five descents and bounds on every table entry](notes/2026-12-16-opus-integration.md) · [Historical estimate](notes/2026-12-16-opus-integration.md#planning-estimate)
- [Real quadratic self-twists, Lemma 3.1(a) and the large-level ranges](notes/2026-12-16-real-twists.md)
- [General modularity criteria and the joint squarefree X₀ exclusion](notes/2026-12-16-hecke-geometry.md)
- [General Galois and geometric arguments in §§3–5](notes/2026-12-16-general-galois.md)
- [Section 8(a), full orders at 64 and 144, and three Table 1 covers](Paper60/X0Batch/README.md)
- [Levels 45, 48, 72 and 96, with 26 Table 1 orders](notes/2026-12-15-table1-integration.md)
- [Full-level curves X(M) for every M ≥ 7 and the first eight full Table 2 orders](notes/2026-12-15-full-level.md)
- [Geometric automorphisms, all five exceptional cases and the level-40 classification](notes/2026-12-15-geometric-hecke.md)
- [Specialization, finite-field descent and squarefree X₀](notes/2026-12-15-specialization.md)
- [Ribet irreducibility](notes/2026-12-15-ribet-irreducibility.md) · [Level 32](certificates/row32/README.md) · [Level 40, genus five](certificates/row40/README.md) · [Level 40, genus nine](companions/ogg-port/CheckRow16.lean)
- [Propositions 6.1 and 6.3 and the Section 7 CM bound](notes/2026-12-15-ordinary.md)
- [Level 33 classification](certificates/row33/README.md) · [Theta transformation and ray-class argument](notes/2026-12-15-theta-ray.md)
- [Level 30 classifications and lift counts](certificates/row30/README.md) · [Section 7 for every level above 200](companions/gonality/SectionSeven.lean)
- [Proof of Remark 9.3](notes/2026-12-13-remark93.md) · [Ogg/CES comparison](notes/2026-12-13-ogg-reuse.md)
- [Theorem status and open work](STATUS.md)
- [Assignments and collaboration](AGENTS.md)
- [FLT replay and mathematical interfaces](companions/ogg-port/README.md)
- [Full gonality replay with Paper 63](companions/gonality/README.md#reusing-the-proofs)
- [CM restriction, theta transformation, the 40 residual levels and X₁(21), X₁(24)](notes/2026-12-13-cm-restriction.md)
- [Hecke characters, CM newforms and residual trace certificates](notes/2026-12-13-ribet-count.md)
- [Level 222 trace certificate](notes/2026-12-13-level222.md)
- [Certificate inputs for level 63](certificates/level63/README.md)
- [Paper computations](../README.md)

## Build and audit

From the cloned repository run the following with Git, Elan, Bash, and Python 3 installed. The project pins Lean `4.37.0-rc1`, Mathlib `31ce06eaadf4`, and Tau Ceti `0f7badd622bd`. Dependency caches are optional. The full numerical certificates and explicit-model checks make the first build memory-intensive. For a focused assignment, start with `lake build Paper60.<module>` and run the relevant axiom checks.

```bash
cd lean
lake exe cache get  # optional Mathlib cache
bash verify.sh
```

`Paper60.lean` is the main import. `Audit.lean` checks exported theorems, including the standalone exceptional and small-level proofs. The audit accepts `propext`, `Classical.choice`, and `Quot.sound`.

`vendor/normalizer-lean` contains the pinned Table 1 and Table 2 dependency closure. The upstream proof library also has its own toolchain and Comparator challenges. [Port provenance](vendor/normalizer-lean/UPSTREAM.md) · [Upstream](https://github.com/F-Najman/normalizer-lean)

## FLT companion

Replay the companion in a separate FLT checkout. The command applies the compatibility patches in this repository, uses the packages on Paper 60's pin, and writes build outputs in the FLT checkout. It runs under Bash on Linux.

```bash
# Run from automorphisms_XDelta/lean.
git clone https://github.com/anthropics/fermats-last-theorem.git ../../flt-paper60
git -C ../../flt-paper60 checkout --detach 6e837e75355538c7f80bab5b956861e86c4eacc2
bash companions/ogg-port/replay.sh ../../flt-paper60
```

To combine this build with the full Paper 63 gonality theorem and continue through Theorem 1.1 and the corollaries, run the joint replay after the FLT companion and a built [Paper 63 checkout](companions/gonality/README.md#reusing-the-proofs):

```bash
PAPER60_JOINT_JOBS=3 PAPER60_JOINT_WORK=../../paper60-joint-work \
  bash companions/ogg-port/replay-joint.sh ../../flt-paper60 PATH/TO/formalization_papers/gonality-density
```

It compiles the companion, the six Section 8 trace families, `Paper60Corollaries` and the [marked moduli companion](companions/moduli/README.md) (`Paper60Moduli`) in dependency order (`-j` workers, objects reused from `PAPER60_JOINT_WORK`), then runs the six family audits, `certificates/eighttrace/replay/CorollaryAudit.lean` and the ten audits in `companions/moduli/audit`. Every axiom report must use only `propext`, `Classical.choice` and `Quot.sound`. On Mordell it took four hours with three workers ([record](notes/2026-12-20-lists-integration.md#checks)). The earlier [joint replay notes](notes/2026-12-16-hecke-geometry.md#replay) describe the staging.

Set `PAPER60_FLT_JOBS` to choose parallelism for the FLT dependency replay. See the [companion README](companions/ogg-port/README.md#replay) for build output locations and the boundary of the verified claims.

The full numerical gonality companion in `companions/gonality/` draws on separate Paper 63 work. The portable FLT replay builds the Hecke and divisor-rigidity slice with public pinned dependencies. [Gonality source and scope](companions/gonality/README.md#reusing-the-proofs)
