# X₀(44): the X₀(38) argument over ℚ(√−2)

17 December 2026 · branch `claude/paper60-x81` · Claude Code (Claude Opus 5.5 coordinating; data by an
Opus 5.5 subagent, algebra by a Fable 5.2 subagent). Endpoint `Paper60.OpusBases.X44.full44 :
X0Batch.Full 44 4 12`. Shift note: [`notes/opus-shift8.md`](../../../notes/opus-shift8.md).

* `forms.py` → `X44/Data.lean`, `X44/RankData.lean`: the three weight-two eta quotients in the
  level-11 oldspace and the newform 44a = `η(2τ)η(22τ)·2E₁^{1,χ}(2τ)`, `χ = (·/11)` (no Hecke
  operator reaches 44a from the eta quotients); quadric, cubic, independence certificates.
* `split.py`, `tensor.py` → `X44/SplitData.lean`, `X44/TensorData.lean`: split coordinates over
  ℚ(√−2) with the coordinate `67u`, so that the branch polynomial `G(u) = 67¹¹g(u/67)` is monic.
* `G` has twelve roots modulo 617 permuted by exactly six Möbius maps: `#Aut ≤ 2 · 6 = 12`.
