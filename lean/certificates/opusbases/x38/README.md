# X₀(38): a non-Galois trigonal curve on a smooth quadric

17 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5 coordinating; data by an
Opus 5.5 subagent, algebra by a Fable 5.2 subagent). Endpoint `Paper60.OpusBases.X38.full38 :
X0Batch.Full 38 4 4`. Shift note: [`notes/opus-shift8.md`](../../../notes/opus-shift8.md).

* `forms.py` → `X38/Data.lean`, `X38/RankData.lean`: S₂(Γ₀(38)) from the eta quotients
  `η₂³η₁₉³/(η₁η₃₈)`, `η₁³η₃₈³/(η₂η₁₉)`, the Hecke translate `T₃` and `U₂` (good-prime translates
  span only three dimensions); the quadric and cubic (Sturm bounds 20, 30); independence of the
  four forms, nine products and fifteen cubic products.
* `split.py` → `X38/SplitData.lean`: split coordinates over ℚ(ω) (ω-certificates by
  `linear_combination … * hw`), the `(3, 3)` model `φ'`, `disc_w F'(u, ·) = 108 g(u)` with `g`
  monic of degree 12, nonsingular coefficient matrix (trivial kernel).
* `tensor.py` → `X38/TensorData.lean`: reduction of quadratic and cubic forms modulo `Q`, `C`.
* `g` has twelve roots modulo 59699 permuted by exactly two Möbius maps (`stabCountF = 2`):
  `#Aut ≤ 2 · 2 = 4` (`X38.Bidegree.card_le`, generic).
