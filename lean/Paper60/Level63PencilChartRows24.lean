import Paper60.Level63PencilChartData
namespace Paper60.Level63.SexticChart
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
-- Each row verifies one integer polynomial remainder in the same chart.
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem row24 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 24 j)) =
      evalPair a b (monomialPair 24) := by
  calc
    _ = 729 * (denom a)^4 * (cubicNum a b)^0 * b^3 * 1^3 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([-11943936, 110481408, -494180352, 1415729664, -2900743488, 4496716944, -5442644016, 5234599080, -4034300580, 2494889505, -1231738083, 479617119, -144191826, 32315112, -5085504, 501552, -23328], [-8957952, 71663616, -264632832, 590664960, -868956336, 841032720, -449991288, -61877520, 387067653, -424194165, 289402065, -140010282, 49345281, -12509640, 2175336, -233280, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [2985984, -23887872, 92192256, -226748160, 395654544, -516236976, 517537512, -403609392, 245294649, -115299369, 41162985, -10800864, 1965384, -221616, 11664])*b^0 + (evalInt a [2985984, -20901888, 68304384, -137541888, 189808272, -188886816, 138842424, -75880152, 30572073, -8847144, 1743768, -209952, 11664])*b^1) * hb
private theorem row25 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 25 j)) =
      evalPair a b (monomialPair 25) := by
  calc
    _ = 729 * (denom a)^3 * (cubicNum a b)^1 * b^2 * 1^3 * 1^1 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([-17915904, 31352832, 410572800, -2537526528, 7425325728, -13950464760, 18482730660, -17875775466, 12586477329, -6078372840, 1499014998, 402097446, -630880245, 352951911, -125704386, 30647160, -5015520, 501552, -23328], [49268736, -369515520, 1263257856, -2531927808, 3099177288, -1889815860, -737933166, 3038805153, -3603866175, 2599048296, -1190815668, 262999872, 68856966, -89003610, 41279625, -11728152, 2140344, -233280, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [4478976, -2239488, -107682048, 500898816, -1176366888, 1766708172, -1824114006, 1305447273, -602753238, 113428026, 68407902, -71728497, 33855489, -10054368, 1930392, -221616, 11664])*b^0 + (evalInt a [-11197440, 76702464, -239578560, 446742864, -542813400, 431559252, -196458210, 3013686, 69884127, -58506624, 27685233, -8567208, 1732104, -209952, 11664])*b^1) * hb
private theorem row26 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 26 j)) =
      evalPair a b (monomialPair 26) := by
  calc
    _ = 729 * (denom a)^4 * (cubicNum a b)^0 * b^2 * 1^4 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([-11943936, 98537472, -383698944, 933493248, -1583551296, 1979672400, -1879420320, 1375506360, -779373900, 340009245, -112354938, 27252936, -4583952, 478224, -23328], [2985984, -23887872, 92192256, -226748160, 395654544, -516236976, 517537512, -403609392, 245294649, -115299369, 41162985, -10800864, 1965384, -221616, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [2985984, -20901888, 68304384, -137541888, 189808272, -188886816, 138842424, -75880152, 30572073, -8847144, 1743768, -209952, 11664])*b^0) * hb
private theorem row27 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 27 j)) =
      evalPair a b (monomialPair 27) := by
  calc
    _ = 729 * (denom a)^3 * (cubicNum a b)^1 * b^1 * 1^3 * 1^2 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([44789760, -362797056, 1364221440, -3138269184, 4884125040, -5333789736, 4029255900, -1857464298, 128448342, 577419759, -543042306, 289708245, -105134922, 26634744, -4560624, 478224, -23328], [4478976, -2239488, -107682048, 500898816, -1176366888, 1766708172, -1824114006, 1305447273, -602753238, 113428026, 68407902, -71728497, 33855489, -10054368, 1930392, -221616, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [-11197440, 76702464, -239578560, 446742864, -542813400, 431559252, -196458210, 3013686, 69884127, -58506624, 27685233, -8567208, 1732104, -209952, 11664])*b^0) * hb
private theorem row28 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 28 j)) =
      evalPair a b (monomialPair 28) := by
  calc
    _ = 729 * (denom a)^4 * (cubicNum a b)^0 * b^1 * 1^5 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([], [2985984, -20901888, 68304384, -137541888, 189808272, -188886816, 138842424, -75880152, 30572073, -8847144, 1743768, -209952, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      ring
private theorem row29 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 29 j)) =
      evalPair a b (monomialPair 29) := by
  calc
    _ = 729 * (denom a)^2 * (cubicNum a b)^2 * 1^6 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([-85660416, 964939392, -4285855152, 10579656240, -16260554952, 15636592188, -7646445279, -2015902242, 7009334271, -6319118529, 3245699727, -864120150, -72687132, 181472157, -88292106, 25036776, -4490640, 478224, -23328], [-75582720, 335083392, -336028176, -1086746544, 4185191916, -6865197120, 6586832844, -3498766974, 198123975, 1309207455, -1157417991, 506442132, -90417141, -29708937, 26606313, -9307872, 1895400, -221616, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [41990400, -281335680, 837253584, -1428408432, 1465712820, -771456960, -106748928, 532872756, -434672811, 162855684, 5375646, -41483016, 24810057, -8287272, 1720440, -209952, 11664])*b^0) * hb
private theorem row30 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 30 j)) =
      evalPair a b (monomialPair 30) := by
  calc
    _ = 729 * (denom a)^3 * (cubicNum a b)^1 * 1^3 * 1^3 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([15676416, -90139392, 219796416, -262125072, 52767936, 345592656, -653283144, 674416125, -473165469, 238805091, -87668082, 23030568, -4129056, 454896, -23328], [-11197440, 76702464, -239578560, 446742864, -542813400, 431559252, -196458210, 3013686, 69884127, -58506624, 27685233, -8567208, 1732104, -209952, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      ring
private theorem row31 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 31 j)) =
      evalPair a b (monomialPair 31) := by
  calc
    _ = 729 * (denom a)^4 * (cubicNum a b)^0 * 1^6 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([2985984, -20901888, 68304384, -137541888, 189808272, -188886816, 138842424, -75880152, 30572073, -8847144, 1743768, -209952, 11664], [])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      ring

theorem rows24 (i : Fin 8) (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers ⟨24+i.val, by omega⟩ j)) =
      evalPair a b (monomialPair ⟨24+i.val, by omega⟩) := by
  fin_cases i
  · exact row24 a b v hb hv
  · exact row25 a b v hb hv
  · exact row26 a b v hb hv
  · exact row27 a b v hb hv
  · exact row28 a b v hb hv
  · exact row29 a b v hb hv
  · exact row30 a b v hb hv
  · exact row31 a b v hb hv

end Paper60.Level63.SexticChart
