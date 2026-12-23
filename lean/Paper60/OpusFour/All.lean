import Paper60.OpusFour.Cover96
import Paper60.OpusFour.Deck96
import Paper60.OpusFour.DiamondParity
import Paper60.OpusFour.Gap128
import Paper60.OpusFour.HurwitzRemark
import Paper60.OpusFour.IndexTwoDescent
import Paper60.OpusFour.MobiusCount
import Paper60.OpusFour.MobiusReduction
import Paper60.OpusFour.Mobius
import Paper60.OpusFour.Ramified26
import Paper60.OpusFour.Ramified28
import Paper60.OpusFour.Ramified40
import Paper60.OpusFour.Ramified44
import Paper60.OpusFour.Row15.Assembly
import Paper60.OpusFour.Row15.Cover
import Paper60.OpusFour.Row15.DimensionX
import Paper60.OpusFour.Row15.FormsData
import Paper60.OpusFour.Row15.FormsEuler
import Paper60.OpusFour.Row15.FormsModular
import Paper60.OpusFour.Row15.Hecke
import Paper60.OpusFour.Row15.Samples
import Paper60.OpusFour.Row18.Assembly
import Paper60.OpusFour.Row18.Cover
import Paper60.OpusFour.Row18.DimensionX
import Paper60.OpusFour.Row18.FormsData
import Paper60.OpusFour.Row18.FormsEuler
import Paper60.OpusFour.Row18.FormsModular
import Paper60.OpusFour.Row18.Hecke
import Paper60.OpusFour.Row18.Samples
import Paper60.OpusFour.Row19Assembly
import Paper60.OpusFour.Row28.Assembly
import Paper60.OpusFour.Row28.Cover
import Paper60.OpusFour.Row28.DimensionX
import Paper60.OpusFour.Row28.FormsData
import Paper60.OpusFour.Row28.FormsEuler
import Paper60.OpusFour.Row28.FormsModular
import Paper60.OpusFour.Row28.Hecke
import Paper60.OpusFour.Row28.Samples
import Paper60.OpusFour.Row29.Assembly
import Paper60.OpusFour.Row29.Cover
import Paper60.OpusFour.Row29.DimensionX
import Paper60.OpusFour.Row29.FormsData
import Paper60.OpusFour.Row29.FormsEuler
import Paper60.OpusFour.Row29.FormsModular
import Paper60.OpusFour.Row29.Hecke
import Paper60.OpusFour.Row29.Samples
import Paper60.OpusFour.Row32.Assembly
import Paper60.OpusFour.Row32.Cover
import Paper60.OpusFour.Row38.Assembly
import Paper60.OpusFour.Row38.Cover
import Paper60.OpusFour.Row38.DimensionX
import Paper60.OpusFour.Row38.FormsData
import Paper60.OpusFour.Row38.FormsEuler
import Paper60.OpusFour.Row38.FormsModular
import Paper60.OpusFour.Row38.Hecke
import Paper60.OpusFour.Row38.Samples
import Paper60.OpusFour.Row4Assembly
import Paper60.OpusFour.Row7Assembly
import Paper60.OpusFour.Separation2
import Paper60.OpusFour.Separation3
import Paper60.OpusFour.Separation4
import Paper60.OpusFour.Separation
import Paper60.OpusFour.Sextics
import Paper60.OpusFour.Table1Genera
import Paper60.OpusFour.Table1Mask
import Paper60.OpusFour.Table1Row1Genus
import Paper60.OpusFour.Table1Row2Genus
import Paper60.OpusFour.Table1Status
import Paper60.OpusFour.Table1Tgap
import Paper60.OpusFour.Table2Decks
import Paper60.OpusFour.Table2Degree
import Paper60.OpusFour.Table2Mask
import Paper60.OpusFour.Table2Row13
import Paper60.OpusFour.Table2Row14
import Paper60.OpusFour.Table2Row15
import Paper60.OpusFour.Table2Row17
import Paper60.OpusFour.Table2Row18
import Paper60.OpusFour.Table2Row19
import Paper60.OpusFour.Table2Row20
import Paper60.OpusFour.Table2Row24
import Paper60.OpusFour.Table2Row26
import Paper60.OpusFour.Table2Row2
import Paper60.OpusFour.Table2Row5
import Paper60.OpusFour.Table2Row9
import Paper60.OpusFour.Table2Status
import Paper60.OpusFour.Table2Tgap
import Paper60.OpusFour.TgapBases
import Paper60.OpusFour.Tgap
import Paper60.OpusFour.TgapTable
import Paper60.OpusFour.TripleCovers
import Paper60.OpusFour.Unramified120
import Paper60.OpusFour.Unramified42
import Paper60.OpusFour.Unramified56
import Paper60.OpusFour.UnramifiedDecks
import Paper60.OpusFour.X128Eight
import Paper60.OpusFour.X128Full
import Paper60.OpusFour.X128Modular

/-! # All modules of the Opus four-hour batch

Imports every module of `Paper60/OpusFour` (so the batch builds together without name clashes)
and prints the axioms of the main endpoints. -/

#print axioms Paper60.OpusFour.X0_128_full_aut
#print axioms Paper60.OpusFour.hurwitz_remark
#print axioms Paper60.OpusFour.table1_full
#print axioms Paper60.OpusFour.Table1Genera.table1_genus_modular
#print axioms Paper60.OpusFour.table2_status
#print axioms Paper60.OpusFour.table2_status_mask
#print axioms Paper60.OpusFour.table2_open
#print axioms Paper60.OpusFour.card_full
#print axioms Paper60.OpusFour.table2_row5_full
#print axioms Paper60.OpusFour.table2_row15_full
#print axioms Paper60.OpusFour.Row29.row29_of_frobenius_realization
#print axioms Paper60.OpusFour.Row15.row15_of_frobenius_realization
#print axioms Paper60.OpusFour.Row28.row28_of_frobenius_realization
#print axioms Paper60.OpusFour.Row38.row38_of_frobenius_realization
#print axioms Paper60.OpusFour.Row18.row18_of_frobenius_realization
#print axioms Paper60.OpusFour.Row32.row32_of_frobenius_realization
#print axioms Paper60.OpusFour.Row4.row4_of_frobenius_realization
#print axioms Paper60.OpusFour.Row7.row7_of_frobenius_realization
#print axioms Paper60.OpusFour.Row19.row19_of_frobenius_realization
#print axioms Paper60.OpusFour.UnramifiedDecks.row5_deck
#print axioms Paper60.OpusFour.UnramifiedDecks.row9_deck
#print axioms Paper60.OpusFour.UnramifiedDecks.row5_of_normal
#print axioms Paper60.OpusFour.UnramifiedDecks.row9_of_normal
#print axioms Paper60.OpusFour.TripleCovers.row6_of_normal
#print axioms Paper60.OpusFour.TripleCovers.row27_of_normal
#print axioms Paper60.OpusFour.IndexTwoDescent.all_modular_of_commute
#print axioms Paper60.OpusFour.Cover96.cover
#print axioms Paper60.OpusFour.Cover96.deck96_ne_one
#print axioms Paper60.OpusFour.Cover96.deck96_sq
#print axioms Paper60.OpusFour.Mobius.ncard_images_le
#print axioms Paper60.OpusFour.Mobius.images28
#print axioms Paper60.OpusFour.TgapBases.X0_120
#print axioms Paper60.OpusFour.Tgap.card_aut_mem_candidates
#print axioms Paper60.OpusFour.Table2Mask.T2Row27.cover
#print axioms Paper60.OpusFour.Table1Mask.T1Row14.genus_H
#print axioms Paper60.OpusFour.Mobius.ncard_images_le_reduction
#print axioms Paper60.OpusFour.Table1Tgap.table1_covered
