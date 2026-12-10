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
private theorem row16 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 16 j)) =
      evalPair a b (monomialPair 16) := by
  calc
    _ = 729 * (denom a)^3 * (cubicNum a b)^1 * a^1 * b^2 * 1^2 * 1^1 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([0, -17915904, 31352832, 410572800, -2537526528, 7425325728, -13950464760, 18482730660, -17875775466, 12586477329, -6078372840, 1499014998, 402097446, -630880245, 352951911, -125704386, 30647160, -5015520, 501552, -23328], [0, 49268736, -369515520, 1263257856, -2531927808, 3099177288, -1889815860, -737933166, 3038805153, -3603866175, 2599048296, -1190815668, 262999872, 68856966, -89003610, 41279625, -11728152, 2140344, -233280, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [0, 4478976, -2239488, -107682048, 500898816, -1176366888, 1766708172, -1824114006, 1305447273, -602753238, 113428026, 68407902, -71728497, 33855489, -10054368, 1930392, -221616, 11664])*b^0 + (evalInt a [0, -11197440, 76702464, -239578560, 446742864, -542813400, 431559252, -196458210, 3013686, 69884127, -58506624, 27685233, -8567208, 1732104, -209952, 11664])*b^1) * hb
private theorem row17 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 17 j)) =
      evalPair a b (monomialPair 17) := by
  calc
    _ = 729 * (denom a)^3 * (cubicNum a b)^1 * a^1 * b^1 * 1^2 * 1^2 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([0, 44789760, -362797056, 1364221440, -3138269184, 4884125040, -5333789736, 4029255900, -1857464298, 128448342, 577419759, -543042306, 289708245, -105134922, 26634744, -4560624, 478224, -23328], [0, 4478976, -2239488, -107682048, 500898816, -1176366888, 1766708172, -1824114006, 1305447273, -602753238, 113428026, 68407902, -71728497, 33855489, -10054368, 1930392, -221616, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [0, -11197440, 76702464, -239578560, 446742864, -542813400, 431559252, -196458210, 3013686, 69884127, -58506624, 27685233, -8567208, 1732104, -209952, 11664])*b^0) * hb
private theorem row18 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 18 j)) =
      evalPair a b (monomialPair 18) := by
  calc
    _ = 729 * (denom a)^2 * (cubicNum a b)^2 * a^1 * 1^5 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([0, -85660416, 964939392, -4285855152, 10579656240, -16260554952, 15636592188, -7646445279, -2015902242, 7009334271, -6319118529, 3245699727, -864120150, -72687132, 181472157, -88292106, 25036776, -4490640, 478224, -23328], [0, -75582720, 335083392, -336028176, -1086746544, 4185191916, -6865197120, 6586832844, -3498766974, 198123975, 1309207455, -1157417991, 506442132, -90417141, -29708937, 26606313, -9307872, 1895400, -221616, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [0, 41990400, -281335680, 837253584, -1428408432, 1465712820, -771456960, -106748928, 532872756, -434672811, 162855684, 5375646, -41483016, 24810057, -8287272, 1720440, -209952, 11664])*b^0) * hb
private theorem row19 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 19 j)) =
      evalPair a b (monomialPair 19) := by
  calc
    _ = 729 * (denom a)^3 * (cubicNum a b)^1 * a^1 * 1^2 * 1^3 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([0, 15676416, -90139392, 219796416, -262125072, 52767936, 345592656, -653283144, 674416125, -473165469, 238805091, -87668082, 23030568, -4129056, 454896, -23328], [0, -11197440, 76702464, -239578560, 446742864, -542813400, 431559252, -196458210, 3013686, 69884127, -58506624, 27685233, -8567208, 1732104, -209952, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      ring
private theorem row20 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 20 j)) =
      evalPair a b (monomialPair 20) := by
  calc
    _ = 729 * (denom a)^4 * (cubicNum a b)^0 * b^6 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([-59719680, 552407040, -2160359424, 3979196928, 348566976, -22830961968, 71199307152, -134876308248, 184697617500, -193162269051, 156865888305, -97894951083, 44448167367, -11757048831, -1281569607, 3392572086, -2097432144, 829273221, -233578890, 47245032, -6590160, 571536, -23328], [98537472, -1003290624, 4872752640, -14908831488, 31882855824, -49732251696, 56641871160, -44126848224, 16144790481, 12524108463, -28073249082, 27548958843, -17919977652, 7930718829, -1956976443, -209032002, 469836855, -251012925, 83293353, -18872352, 2875176, -268272, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [14929920, -119439360, 383325696, -455922432, -848707632, 4874817168, -11281951512, 17179229088, -19059392259, 15876712395, -9840885453, 4234274757, -898755669, -301319757, 393120540, -206082468, 70194681, -16533720, 2630232, -256608, 11664])*b^0 + (evalInt a [-20901888, 191102976, -839434752, 2342691072, -4624997616, 6797370960, -7602624360, 6463745568, -4035346695, 1621750167, -131074200, -373989393, 334565802, -169550091, 58944753, -14416704, 2396952, -244944, 11664])*b^1 + (evalInt a [-8957952, 71663616, -264632832, 590664960, -868956336, 841032720, -449991288, -61877520, 387067653, -424194165, 289402065, -140010282, 49345281, -12509640, 2175336, -233280, 11664])*b^2 + (evalInt a [2985984, -23887872, 92192256, -226748160, 395654544, -516236976, 517537512, -403609392, 245294649, -115299369, 41162985, -10800864, 1965384, -221616, 11664])*b^3 + (evalInt a [2985984, -20901888, 68304384, -137541888, 189808272, -188886816, 138842424, -75880152, 30572073, -8847144, 1743768, -209952, 11664])*b^4) * hb
private theorem row21 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 21 j)) =
      evalPair a b (monomialPair 21) := by
  calc
    _ = 729 * (denom a)^4 * (cubicNum a b)^0 * b^5 * 1^1 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([83607552, -868921344, 4355057664, -13950144000, 31892315328, -54999854064, 73647347472, -77462845992, 63665363340, -39591225279, 16703741025, -2402913762, -2946061773, 3099008160, -1752661071, 691490763, -199560834, 41797944, -6065280, 548208, -23328], [14929920, -119439360, 383325696, -455922432, -848707632, 4874817168, -11281951512, 17179229088, -19059392259, 15876712395, -9840885453, 4234274757, -898755669, -301319757, 393120540, -206082468, 70194681, -16533720, 2630232, -256608, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [-20901888, 191102976, -839434752, 2342691072, -4624997616, 6797370960, -7602624360, 6463745568, -4035346695, 1621750167, -131074200, -373989393, 334565802, -169550091, 58944753, -14416704, 2396952, -244944, 11664])*b^0 + (evalInt a [-8957952, 71663616, -264632832, 590664960, -868956336, 841032720, -449991288, -61877520, 387067653, -424194165, 289402065, -140010282, 49345281, -12509640, 2175336, -233280, 11664])*b^1 + (evalInt a [2985984, -23887872, 92192256, -226748160, 395654544, -516236976, 517537512, -403609392, 245294649, -115299369, 41162985, -10800864, 1965384, -221616, 11664])*b^2 + (evalInt a [2985984, -20901888, 68304384, -137541888, 189808272, -188886816, 138842424, -75880152, 30572073, -8847144, 1743768, -209952, 11664])*b^3) * hb
private theorem row22 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 22 j)) =
      evalPair a b (monomialPair 22) := by
  calc
    _ = 729 * (denom a)^4 * (cubicNum a b)^0 * b^4 * 1^2 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([35831808, -331444224, 1434765312, -3829151232, 6958415808, -8890242480, 7743041424, -3684511800, -957675636, 3755869965, -4052714391, 2855439783, -1476236664, 576785529, -169940106, 36829080, -5563728, 524880, -23328], [-20901888, 191102976, -839434752, 2342691072, -4624997616, 6797370960, -7602624360, 6463745568, -4035346695, 1621750167, -131074200, -373989393, 334565802, -169550091, 58944753, -14416704, 2396952, -244944, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [-8957952, 71663616, -264632832, 590664960, -868956336, 841032720, -449991288, -61877520, 387067653, -424194165, 289402065, -140010282, 49345281, -12509640, 2175336, -233280, 11664])*b^0 + (evalInt a [2985984, -23887872, 92192256, -226748160, 395654544, -516236976, 517537512, -403609392, 245294649, -115299369, 41162985, -10800864, 1965384, -221616, 11664])*b^1 + (evalInt a [2985984, -20901888, 68304384, -137541888, 189808272, -188886816, 138842424, -75880152, 30572073, -8847144, 1743768, -209952, 11664])*b^2) * hb
private theorem row23 (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers 23 j)) =
      evalPair a b (monomialPair 23) := by
  calc
    _ = 729 * (denom a)^3 * (cubicNum a b)^1 * b^3 * 1^3 := by
      rw [← hv]
      simp [Fin.prod_univ_succ, coordinates, powers] <;> ring <;> simp
    _ = _ := by
      change _ = evalPair a b ([-197074944, 1724405760, -6999146496, 17183031552, -27582863904, 28119005496, -12695701212, -12065254722, 31085356797, -34493134365, 24966236502, -12204174420, 3421202832, 174299526, -747850482, 431317953, -149761386, 35091144, -5493744, 524880, -23328], [31352832, -387431424, 2092614912, -6702227712, 14319688680, -21471385716, 22733790642, -15988853007, 5205872835, 3163346784, -5894715141, 4454961282, -2015838819, 458091207, 73435815, -111364227, 50132601, -13600224, 2361960, -244944, 11664])
      unfold cubicNum denom evalPair
      simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (norm := (try simp only [evalInt, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero]; ring)) ((evalInt a [49268736, -369515520, 1263257856, -2531927808, 3099177288, -1889815860, -737933166, 3038805153, -3603866175, 2599048296, -1190815668, 262999872, 68856966, -89003610, 41279625, -11728152, 2140344, -233280, 11664])*b^0 + (evalInt a [4478976, -2239488, -107682048, 500898816, -1176366888, 1766708172, -1824114006, 1305447273, -602753238, 113428026, 68407902, -71728497, 33855489, -10054368, 1930392, -221616, 11664])*b^1 + (evalInt a [-11197440, 76702464, -239578560, 446742864, -542813400, 431559252, -196458210, 3013686, 69884127, -58506624, 27685233, -8567208, 1732104, -209952, 11664])*b^2) * hb

theorem rows16 (i : Fin 8) (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers ⟨16+i.val, by omega⟩ j)) =
      evalPair a b (monomialPair ⟨16+i.val, by omega⟩) := by
  fin_cases i
  · exact row16 a b v hb hv
  · exact row17 a b v hb hv
  · exact row18 a b v hb hv
  · exact row19 a b v hb hv
  · exact row20 a b v hb hv
  · exact row21 a b v hb hv
  · exact row22 a b v hb hv
  · exact row23 a b v hb hv

end Paper60.Level63.SexticChart
