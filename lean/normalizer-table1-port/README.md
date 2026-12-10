# Table 1 on the Paper60 Lean pin

The [patch](0001-port-table1-to-paper60-pin.patch) applies to `normalizer-lean` at commit
`e285925e6e9e14898bc2fa84f10569981e9b148b`. It pins Lean
`v4.37.0-rc1` and mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`
and updates two calls to `Prime.dvd_finsetProd_iff` in the upstream proofs.

From a new clone, use an absolute path to this patch file.

```sh
git clone https://github.com/F-Najman/normalizer-lean.git
cd normalizer-lean
git switch --detach e285925e6e9e14898bc2fa84f10569981e9b148b
git am /absolute/path/to/0001-port-table1-to-paper60-pin.patch
lake exe cache get
lake build Solution.Table1
lake env lean --stdin <<'LEAN'
import Solution.Table1
#check NormalizerLean.Table1.indices
#print axioms NormalizerLean.Table1.indices
LEAN
```

The build and Lean audit passed in an isolated checkout with the cached dependencies
at these revisions. The `Solution.Table1` wrapper reexports `NormalizerDelta.Table1`.
The proof target uses 68 upstream source modules, or 69 including the solution wrapper,
before mathlib dependencies. The endpoint `NormalizerLean.Table1.indices` certifies the
diamond index and the order of the real normalizer quotient for all 42 rows. Lean
reported `propext`, `Classical.choice`, and `Quot.sound` as its axioms.

This patch is for building the normalizer library separately. Connecting the real
normalizer quotient to the compactified complex curve in the paper requires a
comparison theorem.
