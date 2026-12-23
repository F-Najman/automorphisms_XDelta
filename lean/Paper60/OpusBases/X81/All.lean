import Paper60.OpusBases.X81.Classification

/-! # X₀(81): local umbrella

`X81.full81 : X0Batch.Full 81 4 18`. X₀(81) is the cyclic trigonal curve `y³ = t⁶ + 9t³ + 27`,
`t = 3η(27τ)/η(3τ)`. The modules are

* `Data`, `RankData`, `Forms`: eta-quotient coordinates `u, x₁, x₂, Y` of weight two, the cone
  `u x₂ = x₁²` and the cubic `Y³ = x₂³ + 9x₁³ + 27u³` (Sturm bound 55), independence of the four
  coordinates and of nine products;
* `Poles`, `Sections`: the coordinates as functions `rᵢ ∈ L(D)`, `deg D = 6`;
* `Model`: `t`, `y`, `y³ = g(t)`, `ℂ(t, y) = L81`;
* `Cubic`, `Conic`, `Count`: the algebra (no cube root of `g(t)` in `ℂ(t)`, the conic lemma,
  the counting lemma);
* `Action`: every automorphism acts on `t` by a Möbius map permuting the roots of `g`;
* `Classification`: `#Aut ≤ 3 · 6 = 18`, equality by the modular automorphisms. -/

#check (Paper60.OpusBases.X81.full81 : Paper60.X0Batch.Full 81 4 18)
#print axioms Paper60.OpusBases.X81.full81
