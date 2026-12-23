import Paper60.SectionSeven.ResidualPackedEta
import Paper60.SectionSeven.ResidualMatrix

/-! # A level-120 eigenform for T₇ with eigenvalue 4

The packed coefficients were computed using the function `certificates`
in `certificates/residual/generate.py` with M=120, p=7, the ten columns of
`exponents` below, the single row `weights`, and an empty list of targets.
Lean checks each eta product through degree 336 and the action through
the Sturm bound 48. -/

namespace Paper60.SectionSeven.Residual.EightTrace120Eta

open CongruenceSubgroup TauCeti Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (L L_eq Jet chk mono coeffLin)
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def ds : List ℕ := [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60, 120]
private def exponents (i : Fin 10) (d : ℕ) : ℤ :=
  match d with
  | 1 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] i
  | 2 => ![0, 0, 2, 0, 0, 1, 0, 0, 1, 0] i
  | 3 => ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0] i
  | 4 => ![0, 1, 0, 2, 0, 0, 0, 0, 1, 0] i
  | 5 => ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0] i
  | 6 => ![0, 0, 0, 0, 0, 0, 2, 0, 0, 1] i
  | 8 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] i
  | 10 => ![0, 0, 2, 0, 0, 0, 0, 0, 0, 1] i
  | 12 => ![0, 0, 0, 0, 0, 0, 0, 2, 0, 1] i
  | 15 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] i
  | 20 => ![0, 0, 0, 2, 0, 0, 0, 0, 0, 1] i
  | 24 => ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0] i
  | 30 => ![0, 0, 0, 0, 0, 1, 2, 0, 1, 0] i
  | 40 => ![0, 0, 0, 0, 1, 1, 0, 0, 0, 0] i
  | 60 => ![0, 1, 0, 0, 0, 0, 0, 2, 1, 0] i
  | 120 => ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0] i
  | _ => 0

private def orders : Fin 10 → ℕ := ![6, 3, 1, 2, 3, 4, 3, 6, 4, 2]

private theorem etaData (i : Fin 10) : EtaData 120 (exponents i) (orders i) where
  weight := (show ∀ j : Fin 10, (∑ d ∈ (120 : ℕ).divisors, exponents j d) = 2 * 2 by
    decide +kernel) i
  first := (show ∀ j : Fin 10, (∑ d ∈ (120 : ℕ).divisors, (d : ℤ) * exponents j d) =
    24 * (orders j : ℤ) by decide +kernel) i
  second := (show ∀ j : Fin 10, (24 : ℤ) ∣ ∑ d ∈ (120 : ℕ).divisors,
    ((120 / d : ℕ) : ℤ) * exponents j d by decide +kernel) i
  positive := fun d hd ↦ (show ∀ (j : Fin 10) (d : Fin (120 + 1)), d.val ∈ (120 : ℕ).divisors →
    0 < TauCeti.ModularForm.etaQuotientOrder 120 (exponents j) d.val by
      decide +kernel) i ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 120)
        (Nat.dvd_of_mem_divisors hd))⟩ hd
  character := (show ∀ (j : Fin 10) (d : Fin 120), Nat.Coprime d 120 →
    (∏ δ ∈ (120 : ℕ).divisors, kroneckerSym (δ : ℤ) (d.val : ℤ) ^
      (exponents j δ % 2).toNat) = 1 by decide +kernel) i

private def etaQ : Fin 10 → ℕ → ℤ :=
  ![(decode 5 0x107b6304c126bc63093a0d729d08d20eb3930662349bab05417a7bd1054a918423092e708c1f08ba928c2508528c742b081d1574e506c11095270bc26fa39708ba125459083a106c9d083a517be905be8e9b5f0b4a8f9c2507c2136429093a306b9d07d12c7d2505b990a463095271941707c18c8c5909c1f174a909d6ce7bd908c2518b6105ba1173a707b2108c230842129b2707c9cf8c5f0a46146c610639f17c9d08420f84610841ed949f08ba708c210a422f73df0745af7c27084a317be307c211941b07be118be308c20f7c61084210), (decode 5 0xe8c1d054a4e842104412d862949da8e753709ba54c22d177a1493e8c9320f952944b24eb419082a56541887220e9a910741d2a0a0e646ec839cc4e1cec73127b9d4841907e9f2ad292971907c0d2b3a0e4aa5492a2f8399874113741ec832108528fb134a7d28ca52126c2088c1d0532907431073e167d25283172841cc8628e840f39ca14a5211739ce8c1ce939d17b9f06b25082210851d074692a51ce8e2918420c8aa0f93ab27ca0e6b1d07499283e126424f8c2328c9d0952108ba0f941ce83a107ba2f842527ca11845ef7be108c210), (decode 6 0x207a08a0a205207208a0e20b208206a07a02a0b201208a07a0520320b208205200a0720ce0b20620ba09a0720ea0820620d20ca0b209a03a09a09206a05208208205206208e0aa0ba02204209a06a0820ba06a08605a0520720620aa0e204208209a06a0b20720a20ca0920ea0520a208207a07205a05202208a06a07205e0ca08205a0b20b202a09206a0d206a09a06a0820b20720ca0720620820d208a07e05205605208a06a06a07208a06a0920ba09a08208a0920a209206a05209a09a0560a208207a08a05205208a07a08a08a0b20a208206a0b207606a07e05a09a07208a07a08207209a09208609a07207206a08a08a08208608a07e07a0860), (decode 6 0x2083282082082081682082c82082c82080a82082482081a82083482081a82082682081a82082082082c82081c82083282081c82081882082082083482082282081f82081482081582081482082282081a82081a82081c82082282081a82082482082e82082682082082082282082482082882082482081a82081482082682082682081582082882082082081e82082282081482081482082282081e82082282082282082c82082882082082081a82082c82081d82081a82081f82081682082682081c82082282081e82082082081c82082682082482082182082682081c82081c82081a82082282082282082082082182082282081f82081e820821820), (decode 5 0x1084db08c266bbdf0749ad759d09320ec4ad05a1f49ca70a417a8c61063991b42709d630ac1b08ca528c1d05320c5c1b056595a36506c1f0732308422f84ab074a1253d907c9f083a5074ad1745507c68e54db063aaf8c2507c193942b094a708ca508b26c832d08ca907be309b131842307c24c6bd909423173a308adce7c610ac13174e109ca11849f0952908c1f09c1b2951b07b9cf7bd7073e148be106ca718b9d08c18f93e707c22d8ba307ca308c2907426f8c6107bdef7c2307ba317c5f07c2117c2108c611845f08c1ef83e108c210), (decode 5 0xe84e1c8420e83e1184a0f85a148320e84a108220c84a10842148461683a118420c8560e8421084a12842148320e8420e866148360e8420c8320a8421084a0e84a1483e0c84a1283a0e84a10846088461284e1283a0f84211842118421484a1084a10832128321084a1283e1283212842128421083e0c8421083a1282e0c846128420d84e1484a1184a0c8520e84210842108521183a0e83e1083e1283e0e84a0f83a108420f83e148421083a0f84a1284210842118460e83e108421183a118460e842108421084610846108420f83e1184210), (decode 5 0x108419084210942108415084210a4210843d084210b42108421084210942108429084210c42108429084210542108409084210b4210842d0842102c210843108421084210841d084210942108409084210242108425084210742108425084210942108439084210c421084210842105421084390842106c21084150842107c210840d084210b4210841908421094210841d084210842108419084210b421084290842108c210842d0842106421084190842105421084250842109421084210842108c21084250842107c210841d0842108c210), (decode 5 0x108421084210842108421082a10842108421087210842108421083610842108421082a10842108421083e10842108421081a10842108421085a10842108421083210842108421084a10842108421083a10842108421084210842108421083210842108421085a10842108421085210842108421084610842108421085a10842108421083210842108421083210842108421082a10842108421084a10842108421084a10842108421084210842108421084610842108421084a10842108421083e10842108421083a1084210842108461084210), (decode 5 0xe8421c84a04842118420c8621485a0c8521083a108221087a1e83e16832128520c8320e8421082a14842148220a82a0e8421980a0e8460c83a0a8620f8720e83a168420c86a128520e872118420883a1082a1282a0e83a11842148421483210852108120e85210852128421284213832128420c83e0c85211832128420a862128420e84a148521283a0c8420e83a1083a12832118220d85210846168520e862108421082a0e83a1484a0d8320f84a1283e10842108420e84a0f8521183a128420e83a1183a108421184a108460e83e1184210), (decode 6 0x2282082082280e81c82082081d82281c82881e81c82082482482081f82883082882482282382481c81c82281c82082081e81f82882881a81a82081c82882682282082481882481d82081481e82082082082081881e82681e82282281481e82281e81681c82c81f81e81882282382482482482081c82182681e81e82481e81e82c82882182282482082081882081a82682081c81e82082082482281e81f81e81c81a82181e82281c82281e81f81882482282082181e82482082082682082282282182282481c81f82281e82281c82482081c81e82081e82181f82081e81e81e82082082482381f82282082281e82182182081e81f82081f820820821820)]

private def stage0_0 : PackedJet := (decode 2 0x1aaaaaaaaaaaaaaeaaaaaaeaaaaaaaaaaaa9aaaaaa6aaaaaaaaaaabaaaaabaaaaaaaaaaa6aaaa9aaaaaaaaaaeaaaaeaaaaaaaa9aaaa6aaaaaaabaaabaaaaaaa6aa9aaaaaaeaaeaaaa9aa6aaababaaa69aaee97aaa)
private theorem check0_0 : ∀ n : Fin (336 + 1),
    sparseCoefficient 1 (jetMonomial (orders 0)) n = stage0_0 n := by decide +kernel
private def stage0_1 : PackedJet := (decode 3 0x2924525d236ec92476a912b2496476491c52dae499c9649a592d8ec92c71d8dc914723b25ae492391e8a38acce476492db25af495d89cb6bb2352491492491c76477452495bb2496496d9ac91a924ae34e4b2b8ec91c725ca4b64925b258e671c71b8dd72db1b99c8f496cb2a72391b92b965925765ad46e5aecb23764924)
private theorem check0_1 : ∀ n : Fin (336 + 1),
    sparseCoefficient 8 stage0_0 n = stage0_1 n := by decide +kernel
private def stage0_2 : PackedJet := (decode 4 0x786b84954c88884a676488c87a8586e86c898382e8b2858a78788898798888aa887889cb78ab8926d788888279bb8a6b8a468828a3958868a8698788888b878ca8678a8b8aa88788a49c8a68578588a448ca87657a8888d8898687a558858a87a8a98ace78658a8a88688368966b874889898888ab4b87a679978c98c598846797a68888789888875aa7896b89888c8976778695778b88a9977987889a85877899798988779888888)
private theorem check0_2 : ∀ n : Fin (336 + 1),
    sparseCoefficient 15 stage0_1 n = stage0_2 n := by decide +kernel
private theorem check0_3 : ∀ n : Fin (336 + 1),
    sparseCoefficient 120 stage0_2 n = (etaQ 0) n := by decide +kernel

private theorem checkedEta0 (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData 0)) = (etaQ 0 n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := 336) (N := 120) (by decide)
    ds (exponents 0) (orders 0) (by decide) (by decide)
    [stage0_0, stage0_1, stage0_2] (etaQ 0) ⟨by decide, check0_0, by decide, check0_1, by decide, check0_2, by decide, check0_3, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

private def stage1_0 : PackedJet := (decode 2 0x2aaaaaaaaaaaaaaaaeaaaaaaaaaaaeaaaaaaaaaaaaaaaaaaaaa9aaaaaaaaaa6aaaaaaaaaaaaaaaaaabaaaaaaaabaaaaaaaaaaaaaaaa6aaaaaa9aaaaaaaaaaaaaeaaaaaeaaaaaaaaa9aaaa6aaaaaabaabaaaa69aea)
private theorem check1_0 : ∀ n : Fin (336 + 1),
    sparseCoefficient 3 (jetMonomial (orders 1)) n = stage1_0 n := by decide +kernel
private def stage1_1 : PackedJet := (decode 3 0x38e3b254e4ae4b2392352c923b1caeb96492c76c764b63934925724b2d9248e492596575495c85cb1d72492492b9136ddb23964b2396492592cae4aa596cb359627238ee92372c96431c922924b1492476491d91e8ecb6492cb258e4b24b1b92c8db91b93372472472d966723b65b2475c8e3b1b8a5ae496c96c75c6e4b24)
private theorem check1_1 : ∀ n : Fin (336 + 1),
    sparseCoefficient 4 stage1_0 n = stage1_1 n := by decide +kernel
private def stage1_2 : PackedJet := (decode 5 0xe84153742908ba126b1ef752548c20e84af083612ac25095a4e9428c63a116e2b0639d0b42108325383dce8b2109aa1173a1082a0f841cf73dce6e18fa4a4e83dd2641d16da109ca12952108494fb3e52842128c2f083a126c99293db073e108c21081a0c84a4e74a5173a2c8419073290842ce842149d2107c2318424c7da8f9415384a129c1d1641508bdd073a1083a1273a10932108c9cf84650a49ce85ab08424e8321093e917460e731d07499283e126424f8c2328c9d0952108ba0f941ce83a107ba2f842527ca11845ef7be108c210)
private theorem check1_2 : ∀ n : Fin (336 + 1),
    sparseCoefficient 5 stage1_1 n = stage1_2 n := by decide +kernel
private theorem check1_3 : ∀ n : Fin (336 + 1),
    sparseCoefficient 60 stage1_2 n = (etaQ 1) n := by decide +kernel

private theorem checkedEta1 (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData 1)) = (etaQ 1 n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := 336) (N := 120) (by decide)
    ds (exponents 1) (orders 1) (by decide) (by decide)
    [stage1_0, stage1_1, stage1_2] (etaQ 1) ⟨by decide, check1_0, by decide, check1_1, by decide, check1_2, by decide, check1_3, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

private def stage2_0 : PackedJet := (decode 2 0x2aaaaaaaaaaaaeaaaaaaaaaeaaaaaaaaaaaaaaaaaa6aaaaaaaa6aaaaaaaaaaaaaaaaeaaaaaaaeaaaaaaaaaaaaaa6aaaaaa6aaaaaaaaaaaaeaaaaaeaaaaaaaaaa6aaaa6aaaaaaaaeaaaeaaaaaa6aa6aaaaeaeaa66e)
private theorem check2_0 : ∀ n : Fin (336 + 1),
    sparseCoefficient 2 (jetMonomial (orders 2)) n = stage2_0 n := by decide +kernel
private def stage2_1 : PackedJet := (decode 4 0x888a888888888a88888888868a89888a8a8a8a8688868a8888888a87868a88888686868886888a8886888886888886888a8c8888868b8888888a888a88888c868687868a888888868886868886888a8888868a868a8888898c8a868888888a888a8786888884888a868886888688888a8a8886898a8a888a88888689888888848886888a86868a888a898a868a8a8887868888868688888a868b8a888889868688868a898a8786898)
private theorem check2_1 : ∀ n : Fin (336 + 1),
    sparseCoefficient 2 stage2_0 n = stage2_1 n := by decide +kernel
private def stage2_2 : PackedJet := (decode 5 0x10843104c1b0a41d0d41306c1d0841d05c230a4250a41308c110841d094370c4210d42904c1d0ac250a4210742304425074150642508419074210642b054210841506c390c41b0541f0942908c2909c1f0a4170642d09c2d0842108c1d054210542106c1108c19094170a425094250c419084290841b094210d41507c2d0842104c2b054250841305c2107c2508c1f054270b42d08c290841d09c1f074210641b0a42506c1907c170a41d0742b0b42508c1d0ac1d064210741f06c210842905c29094230a41d06c1908c2108c230941f074230)
private theorem check2_2 : ∀ n : Fin (336 + 1),
    sparseCoefficient 10 stage2_1 n = stage2_2 n := by decide +kernel
private theorem check2_3 : ∀ n : Fin (336 + 1),
    sparseCoefficient 10 stage2_2 n = (etaQ 2) n := by decide +kernel

private theorem checkedEta2 (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData 2)) = (etaQ 2 n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := 336) (N := 120) (by decide)
    ds (exponents 2) (orders 2) (by decide) (by decide)
    [stage2_0, stage2_1, stage2_2] (etaQ 2) ⟨by decide, check2_0, by decide, check2_1, by decide, check2_2, by decide, check2_3, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

private def stage3_0 : PackedJet := (decode 2 0x2aaaaaaaaaaaa9aaaaaaaaaaaaa9aaaaaaaaaaaaaaaaaaaaaaaaabaaaaaaaaaaabaaaaaaaaaaaaaaaaaaaaa9aaaaaaaaa9aaaaaaaaaaaaaaaaabaaaaaaabaaaaaaaaaaaaa9aaaaa9aaaaaaaaabaaabaaaaa9a9aba)
private theorem check3_0 : ∀ n : Fin (336 + 1),
    sparseCoefficient 4 (jetMonomial (orders 3)) n = stage3_0 n := by decide +kernel
private def stage3_1 : PackedJet := (decode 4 0x88a888888888889888c888a8886888888888888888a8888888a888788868888888888848888888a8886888888868888888688888888888a888a888888868889888a888a8888888a88888888888688898888888888888884888888868888888a88868886888a8888888a8889888a8886888a888a888888878886888888888886888688888888888a8886888b888a8888888888898886888688888886888a8889888a88878886888988)
private theorem check3_1 : ∀ n : Fin (336 + 1),
    sparseCoefficient 4 stage3_0 n = stage3_1 n := by decide +kernel
private def stage3_2 : PackedJet := (decode 5 0x108521084a1084a1084a1086210832108421085210842108361084a108421086a1082a1083e1085a108421084210826108561082a1084a10842108261082e108421083e1084a108461083e1082a1084e1085a1085a1084610852108421083a1084e1083e1083a108421083210836108521084a10836108321083e1082e108521083a1083a108561085a1084a108461083a108561083a10832108421083a1083e108361084210842108521082e108521084a10846108521083a1083610832108461084210846108461084a1083e1083a1084610)
private theorem check3_2 : ∀ n : Fin (336 + 1),
    sparseCoefficient 20 stage3_1 n = stage3_2 n := by decide +kernel
private theorem check3_3 : ∀ n : Fin (336 + 1),
    sparseCoefficient 20 stage3_2 n = (etaQ 3) n := by decide +kernel

private theorem checkedEta3 (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData 3)) = (etaQ 3 n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := 336) (N := 120) (by decide)
    ds (exponents 3) (orders 3) (by decide) (by decide)
    [stage3_0, stage3_1, stage3_2] (etaQ 3) ⟨by decide, check3_0, by decide, check3_1, by decide, check3_2, by decide, check3_3, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

private def stage4_0 : PackedJet := (decode 2 0x2aaaaaaaaaaaaaaaaeaaaaaaaaaaaeaaaaaaaaaaaaaaaaaaaaa9aaaaaaaaaa6aaaaaaaaaaaaaaaaaabaaaaaaaabaaaaaaaaaaaaaaaa6aaaaaa9aaaaaaaaaaaaaeaaaaaeaaaaaaaaa9aaaa6aaaaaabaabaaaa69aea)
private theorem check4_0 : ∀ n : Fin (336 + 1),
    sparseCoefficient 3 (jetMonomial (orders 4)) n = stage4_0 n := by decide +kernel
private def stage4_1 : PackedJet := (decode 3 0x591c72592492492495c934926b249648e471e964b1cd2493491496391c76391c91c924924ca489c724923d248e395cb34964724b6491cd24924d348a496491d8e491c8a496491c92371c72396c91e92492476497492496592492495c7248e47346a489c934963724b64934933924b1c7648a471c925724b6595cb1b8e4b24)
private theorem check4_1 : ∀ n : Fin (336 + 1),
    sparseCoefficient 5 stage4_0 n = stage4_1 n := by decide +kernel
private def stage4_2 : PackedJet := (decode 4 0x8874868b766887a68aaa89875a7a8669998d8777b89a8676c5b98aa99b6988aba68588a875a684b769788888b4588878976b878774768ac8896a887c56b6898a85b6867a876888679a9b8aa999a88a68588b89899a698a7497678869578688888768898688b88a74899889a98787898a9998888699a688a7989586799a68869a88678865898a8689686988b9999b878a6988887777898769979787889788899898978987787889888)
private theorem check4_2 : ∀ n : Fin (336 + 1),
    sparseCoefficient 24 stage4_1 n = stage4_2 n := by decide +kernel
private theorem check4_3 : ∀ n : Fin (336 + 1),
    sparseCoefficient 40 stage4_2 n = (etaQ 4) n := by decide +kernel

private theorem checkedEta4 (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData 4)) = (etaQ 4 n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := 336) (N := 120) (by decide)
    ds (exponents 4) (orders 4) (by decide) (by decide)
    [stage4_0, stage4_1, stage4_2] (etaQ 4) ⟨by decide, check4_0, by decide, check4_1, by decide, check4_2, by decide, check4_3, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

private def stage5_0 : PackedJet := (decode 2 0x2aaaaaaaaaabaaaaaaaaabaaaaaaaaaaaaaaaaaa9aaaaaaaa9aaaaaaaaaaaaaaaabaaaaaaabaaaaaaaaaaaaaa9aaaaaa9aaaaaaaaaaaabaaaaabaaaaaaaaaa9aaaa9aaaaaaaabaaabaaaaaa9aa9aaaababaa99baa)
private theorem check5_0 : ∀ n : Fin (336 + 1),
    sparseCoefficient 2 (jetMonomial (orders 5)) n = stage5_0 n := by decide +kernel
private def stage5_1 : PackedJet := (decode 3 0x39249248e59648e59639258e58e49259a39249a49258e49649249239649239229249248e49239249239659249259239249648e49238e59259649a49248e59268e49248e48a49239238e49649658e38e59649649249259639249639249249239639258e39248e48e49669649259248e48e48e59629249249649649238e5924)
private theorem check5_1 : ∀ n : Fin (336 + 1),
    sparseCoefficient 24 stage5_0 n = stage5_1 n := by decide +kernel
private def stage5_2 : PackedJet := (decode 4 0x8878c888986878a888a888889878a86868888878a8986878a8b878a8886858a8a888a8a888a888b8887848887858787898686888987868c8a868887868b84888a8b8b878886888687898a8a888a898688888a8889868987898689868788868888868988868b8a878689898a8888868887898888888a888a88898887898686898786898688888a888886878b8a89888888888787888889868989868888888889888988888787898888)
private theorem check5_2 : ∀ n : Fin (336 + 1),
    sparseCoefficient 30 stage5_1 n = stage5_2 n := by decide +kernel
private theorem check5_3 : ∀ n : Fin (336 + 1),
    sparseCoefficient 40 stage5_2 n = (etaQ 5) n := by decide +kernel

private theorem checkedEta5 (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData 5)) = (etaQ 5 n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := 336) (N := 120) (by decide)
    ds (exponents 5) (orders 5) (by decide) (by decide)
    [stage5_0, stage5_1, stage5_2] (etaQ 5) ⟨by decide, check5_0, by decide, check5_1, by decide, check5_2, by decide, check5_3, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

private def stage6_0 : PackedJet := (decode 2 0x2aaaaaaaaaaaaaeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa6aaaaaaaaaaaaaa6aaaaaaaaaaaaaaaaaaaaaaaaaaeaaaaaaaaaaaeaaaaaaaaaaaaaaaaaaaa6aaaaaaaa6aaaaaaaaaaaaaaeaaaaaeaaaaaaaa6aa6aaea)
private theorem check6_0 : ∀ n : Fin (336 + 1),
    sparseCoefficient 6 (jetMonomial (orders 6)) n = stage6_0 n := by decide +kernel
private def stage6_1 : PackedJet := (decode 4 0x888a88888888888688888988888a88888a88888888888a88888888888888888688888988888888888888888888888488888888888688888888888a88888688888688888a88888888888a88888988888a88888688888a88888a88888888888788888688888888888888888688888688888888888888888a88888688888b88888a88888888888888888988888688888688888888888688888a88888988888a888887888886888889888)
private theorem check6_1 : ∀ n : Fin (336 + 1),
    sparseCoefficient 6 stage6_0 n = stage6_1 n := by decide +kernel
private def stage6_2 : PackedJet := (decode 4 0x888988888788888288888b88888e88888e88888988888c88888888888688888b88888788888688888888888488888588888c88888a88888588888488888788888388888c88888688888688888d88888e88888a88888988888688888d88888688888488888888888688888788888588888888888888888c88888388888c88888a88888988888c88888688888588888488888988888888888988888988888a888887888886888889888)
private theorem check6_2 : ∀ n : Fin (336 + 1),
    sparseCoefficient 30 stage6_1 n = stage6_2 n := by decide +kernel
private theorem check6_3 : ∀ n : Fin (336 + 1),
    sparseCoefficient 30 stage6_2 n = (etaQ 6) n := by decide +kernel

private theorem checkedEta6 (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData 6)) = (etaQ 6 n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := 336) (N := 120) (by decide)
    ds (exponents 6) (orders 6) (by decide) (by decide)
    [stage6_0, stage6_1, stage6_2] (etaQ 6) ⟨by decide, check6_0, by decide, check6_1, by decide, check6_2, by decide, check6_3, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

private def stage7_0 : PackedJet := (decode 2 0x2aaaaaaaabaaaaaaaaaaaaaaaaaaaaaaabaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9aaaaaaaaaaaaaaaaa9aaaaaaaaaaaaaaaaaaaaaaaaaaaaabaaaaaaaaaaabaaaaaaaaaaaaaaaaa9aaaaa9aaaaabaaa)
private theorem check7_0 : ∀ n : Fin (336 + 1),
    sparseCoefficient 12 (jetMonomial (orders 7)) n = stage7_0 n := by decide +kernel
private def stage7_1 : PackedJet := (decode 3 0x49249a49249249a49249249249249248e49249248a49249249249249249249249248a49249248a49249249249249249249249249a49249248a49249249e49249249a49249249249249249249249249649249248a49249248a49249249249249248a49249249a49249249649249249a49249248e49249248a4924924964924)
private theorem check7_1 : ∀ n : Fin (336 + 1),
    sparseCoefficient 12 stage7_0 n = stage7_1 n := by decide +kernel
private def stage7_2 : PackedJet := (decode 4 0x888888988888888888688888888888d88888888888688888888888488888888888888888888888688888888888788888888888588888888888888888888888888888888888c88888888888388888888888c88888888888a88888888888988888888888c88888888888688888888888588888888888488888888888988888888888888888888888988888888888988888888888a888888888887888888888886888888888889888888)
private theorem check7_2 : ∀ n : Fin (336 + 1),
    sparseCoefficient 60 stage7_1 n = stage7_2 n := by decide +kernel
private theorem check7_3 : ∀ n : Fin (336 + 1),
    sparseCoefficient 60 stage7_2 n = (etaQ 7) n := by decide +kernel

private theorem checkedEta7 (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData 7)) = (etaQ 7 n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := 336) (N := 120) (by decide)
    ds (exponents 7) (orders 7) (by decide) (by decide)
    [stage7_0, stage7_1, stage7_2] (etaQ 7) ⟨by decide, check7_0, by decide, check7_1, by decide, check7_2, by decide, check7_3, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

private def stage8_0 : PackedJet := (decode 2 0x2aaaaaaaaaabaaaaaaaaabaaaaaaaaaaaaaaaaaa9aaaaaaaa9aaaaaaaaaaaaaaaabaaaaaaabaaaaaaaaaaaaaa9aaaaaa9aaaaaaaaaaaabaaaaabaaaaaaaaaa9aaaa9aaaaaaaabaaabaaaaaa9aa9aaaababaa99baa)
private theorem check8_0 : ∀ n : Fin (336 + 1),
    sparseCoefficient 2 (jetMonomial (orders 8)) n = stage8_0 n := by decide +kernel
private def stage8_1 : PackedJet := (decode 4 0x88a88888686888888888a8c86898a888a86888888888a88888a8888888689888888888688868a86868888888688898a88868688888888888a8a888a88898688888a8a888888868a8888888788888884888886888a888688898688868a888a8a88888888898a888888888888888a86878686888a8688888886878a888a88888a88888b8688888a8886868788888886888889888a888a88878a88868689868888898a88898687898888)
private theorem check8_1 : ∀ n : Fin (336 + 1),
    sparseCoefficient 4 stage8_0 n = stage8_1 n := by decide +kernel
private def stage8_2 : PackedJet := (decode 5 0xe842128420c83a0f8320c852148420e84a148360e8421085a168421683a128620e83a10842118320e83e148320d82a1083a1382a108420e83e0e8621084a0a83e128420e85a1284a108521084a0a83e12842128421083a0e84a1283e1483e118421081a0e84a0e84a1283a108421283211842108420e85211842128420c85a108420e84a13842118420e83e0e83a1083a1083a108320e84a128461484a0f85a10842118320e83e128460e8320f84a1283e10842108420e84a0f8521183a128420e83a1183a108421184a108460e83e1184210)
private theorem check8_2 : ∀ n : Fin (336 + 1),
    sparseCoefficient 30 stage8_1 n = stage8_2 n := by decide +kernel
private theorem check8_3 : ∀ n : Fin (336 + 1),
    sparseCoefficient 60 stage8_2 n = (etaQ 8) n := by decide +kernel

private theorem checkedEta8 (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData 8)) = (etaQ 8 n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := 336) (N := 120) (by decide)
    ds (exponents 8) (orders 8) (by decide) (by decide)
    [stage8_0, stage8_1, stage8_2] (etaQ 8) ⟨by decide, check8_0, by decide, check8_1, by decide, check8_2, by decide, check8_3, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

private def stage9_0 : PackedJet := (decode 2 0x2aaaaaaaaaaaaabaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa9aaaaaaaaaaaaaa9aaaaaaaaaaaaaaaaaaaaaaaaaabaaaaaaaaaaabaaaaaaaaaaaaaaaaaaaa9aaaaaaaa9aaaaaaaaaaaaaabaaaaabaaaaaaaa9aa9aaba)
private theorem check9_0 : ∀ n : Fin (336 + 1),
    sparseCoefficient 6 (jetMonomial (orders 9)) n = stage9_0 n := by decide +kernel
private def stage9_1 : PackedJet := (decode 3 0x48e59239249248e49229249259249248e49249238e48e48e49239259649248e69249249249248e59249259a49249249259259249249249249258e48e49249239248e49a48e29249228e49249a49259238e49249659249249a49249a39249249648e48e59249229248e48e49249258e49249659259258e49648e3923924964)
private theorem check9_1 : ∀ n : Fin (336 + 1),
    sparseCoefficient 10 stage9_0 n = stage9_1 n := by decide +kernel
private def stage9_2 : PackedJet := (decode 4 0xe868b8a82888c8a8786888689888a8c8a88888b8c868b898b8888888985848487888a8a888788898688888887848a898885868688888486888b878d868686888888868a8889888c8a89898c88838989888a8886888c8a8788888c8a8588878686878785888a89888a84848788868a868a8889848a8b8888868a87898b8a888988898a868889868a8689888686888788878888868789888a8a8789888a878989888687888788888988)
private theorem check9_2 : ∀ n : Fin (336 + 1),
    sparseCoefficient 12 stage9_1 n = stage9_2 n := by decide +kernel
private theorem check9_3 : ∀ n : Fin (336 + 1),
    sparseCoefficient 20 stage9_2 n = (etaQ 9) n := by decide +kernel

private theorem checkedEta9 (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData 9)) = (etaQ 9 n : ℂ) := by
  rw [coeff_etaForm]
  have h := etaCoeff_of_stages (precision := 336) (N := 120) (by decide)
    ds (exponents 9) (orders 9) (by decide) (by decide)
    [stage9_0, stage9_1, stage9_2] (etaQ 9) ⟨by decide, check9_0, by decide, check9_1, by decide, check9_2, by decide, check9_3, trivial⟩ n hn
  exact congrArg (fun z : ℤ ↦ (z : ℂ)) h

private theorem etaCoeff (i : Fin 10) (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (etaForm (etaData i)) = (etaQ i n : ℂ) := by
  fin_cases i
  · exact checkedEta0 n hn
  · exact checkedEta1 n hn
  · exact checkedEta2 n hn
  · exact checkedEta3 n hn
  · exact checkedEta4 n hn
  · exact checkedEta5 n hn
  · exact checkedEta6 n hn
  · exact checkedEta7 n hn
  · exact checkedEta8 n hn
  · exact checkedEta9 n hn

private def weights : Fin 1 → Fin 10 → ℤ :=
  ![![-4, 2, 1, -2, 4, 4, -3, 6, -4, 2]]

private noncomputable def family (i : Fin 1) : SH (Gamma0 120) :=
  ∑ j : Fin 10, (weights i j : ℂ) • etaForm (etaData j)

private def q (i : Fin 1) (n : ℕ) : ℤ :=
  ∑ j : Fin 10, weights i j * etaQ j n

private theorem coeff_family (i : Fin 1) (n : ℕ) (hn : n ≤ 336) :
    coeffLin 120 n (family i) = (q i n : ℂ) := by
  simp [family, q, map_smul, smul_eq_mul, etaCoeff _ _ hn]

private def A : Matrix (Fin 1) (Fin 1) ℤ :=
  ![![4]]

private theorem sturm : (Gamma0 120).index ≤ 6 * 48 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 1, ∀ n : Fin (48 + 1),
    heckeCoefficient 7 (q i) n = ∑ j : Fin 1, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 120 7 (family i) = ∑ j : Fin 1, (A j i : ℂ) • family j :=
  hecke_eq_of_jet sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A check

theorem eigen :
    ∃ f : SH (Gamma0 120), f ≠ 0 ∧ heckeGamma0 120 7 f = ((4 : ℝ) : ℂ) • f := by
  refine ⟨family 0, ?_, ?_⟩
  · intro hz
    have hc := coeff_family 0 1 (by decide)
    rw [hz, map_zero] at hc
    exact (by decide +kernel : q 0 1 ≠ 0) (by exact_mod_cast hc.symm)
  · simpa [A, Fin.sum_univ_one] using action 0

#print axioms eigen

end Paper60.SectionSeven.Residual.EightTrace120Eta
