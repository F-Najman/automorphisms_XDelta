import Paper60.OpusBases.X54.Classification

/-! # X₀(54): local umbrella

`X54.full54 : X0Batch.Full 54 4 36`. The canonical model of X₀(54) is the quadric
`y₀y₃ = y₁y₂` with the cubic `y₀³ − 8y₁³ + y₂³ + y₃³ = 0`; in `t = y₁/y₀`, `w = y₂/y₀` it is
`t³(w³ − 8) + w³ + 1 = 0`, cyclic trigonal over both rulings. The modules are

* `Data`, `RankData`, `Forms`, `Poles`, `Sections`: the eta quotients `y₀ = η₃⁻¹η₆³η₉³η₁₈⁻¹`,
  `y₁ = η₆²η₁₈²`, `y₂ = −η₃²η₉²`, `y₃ = −η₃³η₆⁻¹η₉⁻¹η₁₈³`, the two relations (Sturm bound 55), the
  coordinates `rᵢ = yᵢ/y₁ ∈ L(D)`, `deg D = 6`;
* `Model`: `t`, `w`, the curve, `ℂ(w, t) = L54`;
* `Cyclic`, `Count`, `Ruling`, `Dichotomy`: the algebra (`t³ ∈ ℂ(w)` is not a cube, counting,
  every automorphism preserves the ruling `w` with a Möbius action on the six branch points or
  exchanges the rulings);
* `Classification`: `#Aut ≤ 2 · 3 · 6 = 36`, equality by the modular automorphisms. -/

#check (Paper60.OpusBases.X54.full54 : Paper60.X0Batch.Full 54 4 36)
#print axioms Paper60.OpusBases.X54.full54
