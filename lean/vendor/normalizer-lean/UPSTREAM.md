# normalizer-lean

The Lean sources in this directory come from the upstream `normalizer-lean` project
at commit `e285925e6e9e14898bc2fa84f10569981e9b148b`. The upstream license is included
in [LICENSE](LICENSE). The vendored source consists of the 69 modules in the combined
local import closure of `NormalizerDelta.Table1` and `NormalizerDelta.Table2`.
See [SOURCE-SHA256SUMS](SOURCE-SHA256SUMS) for the hash of each vendored Lean source.
[Upstream repository](https://github.com/F-Najman/normalizer-lean/tree/e285925e6e9e14898bc2fa84f10569981e9b148b)

The source port changes two calls from `Prime.dvd_finset_prod_iff` to
`Prime.dvd_finsetProd_iff`, in `NormalizerDelta.Gamma1Count` and
`NormalizerDelta.SL2Surj`. The local Lake configuration pins Lean
`v4.37.0-rc1` and mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

From the Paper60 root, build both proof entry points with
`lake build NormalizerDelta.Table1 NormalizerDelta.Table2`.
