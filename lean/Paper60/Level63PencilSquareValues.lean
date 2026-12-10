import Paper60.Level63PencilChartRows0
import Paper60.Level63PencilChartRows8
import Paper60.Level63PencilChartRows16
import Paper60.Level63PencilChartRows24
import Paper60.Level63QuotientAction

/-! The three finite branch values of the quotient pencil.
The two independent square roots are functions on the actual meromorphic field. -/
namespace Paper60.Level63.SexticChart
open CanonicalQExpansion QuotientPencil MvPolynomial
open scoped BigOperators

noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {K : Type*} [Field K] [Algebra ℂ K] [CharZero K]

private theorem monomial_value (i : Fin 32) (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*(∏ j, coordinates a b v (powers i j)) = evalPair a b (monomialPair i) := by
  by_cases h : i.val < 8
  · simpa only [Nat.zero_add] using rows0 ⟨i.val, h⟩ a b v hb hv
  by_cases h' : i.val < 16
  · let j : Fin 8 := ⟨i.val-8, by omega⟩
    have he : (⟨8+j.val, by omega⟩ : Fin 32) = i := by apply Fin.ext; dsimp [j]; omega
    simpa only [he] using rows8 j a b v hb hv
  by_cases h'' : i.val < 24
  · let j : Fin 8 := ⟨i.val-16, by omega⟩
    have he : (⟨16+j.val, by omega⟩ : Fin 32) = i := by apply Fin.ext; dsimp [j]; omega
    simpa only [he] using rows16 j a b v hb hv
  · let j : Fin 8 := ⟨i.val-24, by omega⟩
    have he : (⟨24+j.val, by omega⟩ : Fin 32) = i := by apply Fin.ext; dsimp [j]; omega
    simpa only [he] using rows24 j a b v hb hv

private def sumValue (w : Fin 32 → ℤ) (x : Fin 9 → K) :=
  ∑ i, (w i : K) * ∏ j, x (powers i j)

private theorem sum_scale (w : Fin 32 → ℤ) (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*sumValue w (coordinates a b v) =
      ∑ i, (w i : K) * evalPair a b (monomialPair i) := by
  rw [sumValue, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, monomial_value i a b v hb hv]

private theorem numerator_coefficients (x : Fin 9 → K) :
    aeval x (form numeratorTerms) = sumValue numeratorWeights x := by
  simp [form, numeratorTerms, sumValue, numeratorWeights, powers, Fin.sum_univ_succ, Fin.prod_univ_succ]
  <;> ring

private theorem numerator_sum (a b : K) :
    (∑ i, (numeratorWeights i : K)*evalPair a b (monomialPair i)) = evalPair a b numeratorPair := by
  simp only [Fin.sum_univ_succ, numeratorWeights, monomialPair, evalPair, numeratorPair,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
  norm_num [evalInt] <;> ring

theorem numerator_on_chart (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*aeval (coordinates a b v) (form numeratorTerms) = evalPair a b numeratorPair := by
  rw [numerator_coefficients, sum_scale _ a b v hb hv, numerator_sum]

private theorem denominator_coefficients (x : Fin 9 → K) :
    aeval x (form denominatorTerms) = sumValue denominatorWeights x := by
  simp [form, denominatorTerms, sumValue, denominatorWeights, powers, Fin.sum_univ_succ, Fin.prod_univ_succ]
  <;> ring

private theorem denominator_sum (a b : K) :
    (∑ i, (denominatorWeights i : K)*evalPair a b (monomialPair i)) = evalPair a b denominatorPair := by
  simp only [Fin.sum_univ_succ, denominatorWeights, monomialPair, evalPair, denominatorPair,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
  norm_num [evalInt] <;> ring

theorem denominator_on_chart (a b v : K)
    (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) (hv : denom a*v^3 = cubicNum a b) :
    729*(denom a)^4*aeval (coordinates a b v) (form denominatorTerms) = evalPair a b denominatorPair := by
  rw [denominator_coefficients, sum_scale _ a b v hb hv, denominator_sum]

theorem conjugate_square (a b : K) (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) :
    (evalPair a b conjugatesPair)^2 = (evalPair a b numeratorPair)^2+12*(evalPair a b numeratorPair)*(evalPair a b denominatorPair)+144*(evalPair a b denominatorPair)^2 := by
  simp only [evalPair, conjugatesPair, numeratorPair, denominatorPair, evalInt, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
  linear_combination (norm := (simp only [evalInt, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]; ring)) (evalInt a [-1343024062303455149241139200, 24308735527692538201264619520, -204221358100581976206231994368, 1030648852111496086954004447232, -3288195271263271498708080918528, 5636953025821981248555275255808, 3478902240087316680643545661440, -57392732029402061971165991927808, 205285175760042333153163622154240, -447023555095297425520999629717504, 584058796683693377046571784650752, -50266763841900211226492781772800, -2098183879923602132138309851115520, 6851528551759927785453225344802816, -14604050863282168838573557212450816, 24554786507540098922990221426704384, -34640003701251647614112539829345280, 42217288484426847551514233016041472, -45194900196477678086127419744679936, 42946038951317873814339019883169792, -36477644277676699594113537676852224, 27827602599753720926437479518951424, -19128336236492209793027075582954496, 11872268002109330581192221158959104, -6660974514222725227317850911823872, 3379275148113669678313370931505152, -1549492577161666745163002726344704, 641353918161328343241239773734912, -239139228110215854131444880082944, 80083270412579408956331581347840, -23986575367021752276727771794432, 6389836053209467730903738935296, -1502409153622039486444346379264, 308492286770579150740497942528, -54465472368835107049048688640, 8068431614176852548413792256, -959556372438313823287458816, 82726204769685445096046592, -3356769475005799198445568, -339192034962437069807616, 80968602840112512405504, -7796001334274581413888, 347653537482597580800, 7853428329255272448, -2116230207088951296, 123395347352125440, -2742118830047232]) * hb

theorem root_constant (a b : K) (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) :
    (evalPair a b rootAPair)^2-144*(evalPair a b rootBPair)^2 = ((evalPair a b numeratorPair)-20*(evalPair a b denominatorPair))*(evalPair a b numeratorPair) := by
  simp only [evalPair, rootAPair, rootBPair, numeratorPair, denominatorPair, evalInt, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
  linear_combination (norm := (simp only [evalInt, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]; ring)) (evalInt a [-147272536757961290115396403200, 3436027331431355983497372106752, -39274840675381063478949326094336, 293074674866142454822531422486528, -1605213350448837357959239544340480, 6879003313838338140814167328161792, -24009891274315978514668869455904768, 70153749861016969416918368177160192, -175039296075599306684308984216240128, 378563443709065634876679458461679616, -717943908669230250556836993849249792, 1204950796446442315090451008974704640, -1802886797909331685805957845568953344, 2419227966144337706656912257400154112, -2925526703723530801347554557993128960, 3200886196089131837701465758887362560, -3178849667486086273234504710777126912, 2872894167904359254266238162921791488, -2367504250608257186839177917308580864, 1781696965406226172049404172480845824, -1225725014871506511394249350485311488, 771282816194519071129335575909947392, -443957740950650178941435307256704000, 233676397653223316694036780785541120, -112368281945979433531651294544888832, 49292130691939947600303489661249536, -19681096010299679772094191453333504, 7129929744671586190254104283334656, -2333215762962336752341801442337792, 685339391796600307515871188307968, -179003501219990918996983691467776, 40960878772179644083141898323968, -7998973894011471563736959459328, 1260905528081269627180697954304, -135513261685879555545121932288, 542385681233274184953360384, 4229681629225887082251878400, -1292113628453846294121738240, 257986930474415246292163584, -39653760837044967682590720, 4880026271794120824775680, -482844326937772571283456, 37848601286879096991744, -2275138735409018437632, 98866580270072315904, -2771596607470239744, 37704133913149440]) * hb

theorem root_linear (a b : K) (hb : b^2 = (a^2-a+1)*b-2*a^2+5*a-4) :
    2*(evalPair a b rootAPair)*(evalPair a b rootBPair)-12*(evalPair a b rootBPair)^2 = -((evalPair a b numeratorPair)-20*(evalPair a b denominatorPair))*(evalPair a b denominatorPair) := by
  simp only [evalPair, rootAPair, rootBPair, numeratorPair, denominatorPair, evalInt, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
  linear_combination (norm := (simp only [evalInt, Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]; ring)) (evalInt a [-819742094324479291092369408, 21462021931928584934928678912, -269182976029240677762475229184, 2164769693142456851360661897216, -12586264607705665155358884102144, 56502231108183896963635636862976, -204107987359912834483877924831232, 610203943689306949938274991013888, -1540294374168161126400379563638784, 3331228089821781748425246299013120, -6239463043855317498737218676367360, 10199321756370478011109413624606720, -14623294563581299743240229634021376, 18431091111008772251393692088466432, -20400168115817796547891762199870976, 19711237989660894111377800334356992, -16380998309293055705692207849870080, 11301600142198115064361502575852032, -5848408539685107922733969423459328, 1291972349697369811229716257406464, 1652620942696314635206498519858944, -2938137104604041283208487420441088, 2990143989824094277065746576163072, -2389832467767626815736750215977984, 1620577285882503913286046244150272, -961670006684421077140147896376320, 507007326316164662218005917397504, -239421706363880325124971266958336, 101714426693473892717900320358400, -38957307578088742463890044063744, 13459044111502322511168913771776, -4191375100598269811057568609792, 1174496484743330513244524649216, -295320938824390289148688015872, 66377505140119182967232910336, -13269702635144883258225255936, 2344499504778945171409986816, -363156724736101348084753920, 48816656283859280223450624, -5620931398071506877170688, 545044922652568822917120, -43506454229800092389376, 2769591176002127388672, -134213177519088648192, 4596362433915420672, -97116708564172800, 914039610015744]) * hb

end
end Paper60.Level63.SexticChart
