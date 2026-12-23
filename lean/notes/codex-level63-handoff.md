# Paper 60 handoff to Codex — two level-63 Hecke tests at 2

For a fresh GitHub checkout, start a separate topic branch from
`origin/codex/paper60-intersection-conductor` and work from its `lean/`
directory. Follow the [build instructions](../README.md#build-and-audit).
The local paths and caches below apply only to the existing Mordell setup.

Work in `/home/fnajman/Documents/Codex/2026-11-29/i-want-to-be-doing-formalizations/work/paper60-rank-two/lean` on Mordell.
Use the Najman Lean formalization skill. Read AGENTS.md, HANDOFF.md,
STATUS.md and notes/2026-12-17-eisenstein.md. Use the revision containing
this handoff and certificates/eighttrace/level63_candidates.py. The last
proof snapshot is `e142e4884090`. Preserve the level-81 proof. Opus owns
the ordinary curve at level 60 in a separate checkout.

## Aim

Prove `(30 : ℝ) ≤ Paper60.OggPort.Scan.fullTrace (maskSub _ hv) 2 (by decide)`
for each mask below. Prove validB explicitly and give closed corollaries.
Check membership in Scan.residualJobs. The strict threshold is 9. Both
curves have genus 17. Twelve forms only give a lower bound.

| Priority | Mask | Generator modulo sign | Signed period | Candidate dimension | Candidate trace |
|---|---|---:|---:|---:|---:|
| A | `0x4490014002800922` | 11 | 6 | 12 | 30 |
| B | `0x6880800180010116` | 2 | 6 | 12 | 30 |

All four level-63 groups have order 12. Use separate modules and namespaces
for A and B. The other masks 0x40840a0420502102 and 0x40a05020040a0502
had no nonzero stable part in this particular search. Other constructions
may work there.

## Reproduce the input

From lean/ run `python3 -B certificates/eighttrace/level63_candidates.py`
using Sage's Python. Pass either hexadecimal mask to print the candidate
Lean definitions. Copy the output inside a new namespace under
Paper60.OggPort.Scan.Eisen after importing SectionEightEisenTrace. In
temporary Lean files both sets of tables elaborated and both matrix traces
`(D * A * A).trace = 30` passed decide +kernel. The operator identities
on forms are still open.

The full initial product spaces failed stability. The script repeatedly
takes the left kernel of the two residual matrices on the truncated
expansions, restricts to that kernel and saturates the final integral lattice.
This is search only. The matrices use column images, A for T₂ and D for
the inverse diamond. Reuse these bases.

## Proof sequence

1. Read companions/gonality/SectionEightEisenTrace.lean, especially
   Eisen.certificate. Check the 144 terms, degrees, the matrix W with
   multiplier 63504 and the trace first. The minor equation is
   `∑ k, W i k * q j (degrees k) = if i = j then 63504 else 0`.
2. Adapt SectionEightEisen81Orbit.lean and Eisen.invariant_cycle to blocks
   of six with the indicated generator. Use
   `UnitRow.periods_pending.2.2.2.2.2.1` for level 63. Adapt the unit and
   convolution proofs in SectionEightEisen81Boundary.lean.
3. Prove the Fourier coefficients through 96 inclusive, and both operator
   identities through 48 inclusive. The even term of T₂ uses `dilate e 32`.
   The inverse diamond uses `dilate e 2`. Split proofs by degree as in the
   level-81 coefficient modules and SectionEightEisen81Operators.lean.
   Check memory before overlapping large kernel computations.
4. Apply Eisen.certificate and UnitRow.quad_cusp. For a nonidentity
   minor see SectionEightEisenLarge.lean. Give the corresponding TraceTest
   and both_of_trace_job applications. Finish A, then B. If both pass,
   explore the other two masks only within your file scope.

## Environment on Mordell

This Bash setup worked for both scratch checks. The paths in /tmp are
local caches. Use them only while present at the pinned revisions. On a
fresh machine follow the joint replay in notes/2026-12-17-eisenstein.md.

```bash
export D=/tmp/p60-p41b-1709afb-YkENhZ TC=/tmp/p60-intersections-d21877e
export W=/tmp/p60-merge-ed49285
cd /home/fnajman/Documents/Codex/2026-11-29/i-want-to-be-doing-formalizations/work/paper60-rank-two/lean
source "$D/env"
source /tmp/p60-e8-18ea/jointenv
export S=/tmp/p60-trace2-b8963cc
out=$(mktemp -d /tmp/p60-level63.XXXXXXXX)
export LEAN_PATH="$out:$S:$W/joint:$W/main:$D/scanJoint:$TC/together:$JS/jointobj:$W/co:$LEAN_PATH"
cd /home/fnajman/Documents/Codex/2026-11-29/i-want-to-be-doing-formalizations/work/paper60-rank-two/lean/companions/gonality
python3 -B ../../certificates/eighttrace/level63_candidates.py 0x4490014002800922 > "$out/A.txt"
python3 -B ../../certificates/eighttrace/level63_candidates.py 0x6880800180010116 > "$out/B.txt"
```

Compile in dependency order with
`lean -j2 -s65536 -o "$out/$m.olean" "$m.lean"` after setting m to each
module name. Use #print axioms on each endpoint. Accept only propext,
Classical.choice and Quot.sound. No admissions, new axioms or native decision
shortcuts.

## Ownership and delivery

Create only `companions/gonality/SectionEightEisen63*.lean`,
`certificates/eighttrace/level63work/` and `notes/codex-63-results.md`.
Leave existing generators, global CSV files, counts, audit modules, project
documentation and the manifest to the integrator. Do not edit the Opus
checkout, dependencies or shared caches. No push or merge.

Commit only your files locally. Return the commit IDs, imports, exact
theorem statements, axiom reports, replay commands and any open assumptions.
For each proven row identify the mask to add to eisenJobs. The integrator
must update the reports and generator checks together. Do not route the
level-63 masks through the original prime-level generation loop. It assumes
full-space stability and would give the same filename to both masks.
