# GAP checks for X₁(30)

See [the note](../../notes/2026-12-15-x1-30-descent.md). From this directory:

```bash
sage mgroup.sage          # writes mgroup.data: M on the 32 cusps, images of elliptic elements
gap -q mgroup.g           # M = SmallGroup(32,43); classes of the elliptic images
gap -q braid.g            # one Hurwitz orbit of generating vectors (braid.out)
gap -q run_642224.g       # one file per (order, signature); outputs run_*.out
gap -q g384.g             # no (2,3,8) generating vector at order 384 (g384.out)
gap -q o64.g              # (4,4,4) groups of order 64 (o64.out)
gap -q hits.g             # normalizer data of the surviving groups (hits.out)
```

`search.g` holds the shared functions. Runs of a few seconds to a minute each, small memory.
