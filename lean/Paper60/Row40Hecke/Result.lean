import Paper60.Row40Hecke.Cover
import Paper60.Row40Hecke.Hecke7
import Paper60.Row40Hecke.Upstairs

/-! # Level 40: the genus-nine curve of Table 1, row 16, over the genus-five row 17

Endpoints in namespace `Paper60.Row40Hecke` (zero-based Table 1 rows):

* Stage 2. `Da_le_Db`, `relIndex_Da_Db`, `cover`: X → Y is an unramified double cover.
  `card_deckGroup`, `card_deckNormalizer_le`, `deckNormalizer_modular`: the deck group has order
  two, its normalizer has order at most 64 and consists of modular automorphisms.
  `row16_of_normal`, `row16_of_fibres`: X has exactly 64 automorphisms, all modular, provided the
  deck group is normal in Aut(X). Normality is an open hypothesis.
* Stage 3. `basis40`, `finrank_S40`: the five eta forms are a basis of S₂(Γ_Δ′(40)).
  `toMatrix_T7`, `toMatrix_E7`, `toMatrix_B`, `charpoly_B`: the matrices of the genuine T₇, ⟨7⟩
  and B = ⟨7⟩⁻¹T₇², and the characteristic polynomial (X − 4)⁴(X − 16) of B.
* Stage 4. `delta_sq`, `delta_eq_self_iff`, `eigenspace_delta_one`, `finrank_eigenspace_delta_one`:
  δ = ⟨9⟩ is an involution of S₂(Γ_Δ(40)), and its +1 eigenspace is the pullback of the five
  forms on Y. `pullbackY_T7`, `pullbackY_E7`, `pullbackY_B`: Hecke compatibility.
  `B_quadratic_of_delta`: (B − 4)(B − 16) = 0 on the +1 eigenspace. `identity_iff`,
  `identity_of_minus`: 32(I − δ) = (B − 4I)(B − 16I) on S₂(Γ_Δ(40)) is equivalent to
  (B − 4)(B − 16) = 64 on the −1 eigenspace, and follows from T₇ = 0 there. That vanishing is
  not proved. -/
