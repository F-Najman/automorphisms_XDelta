import NormalizerDelta.Table2
import Paper60.AutomorphismTables
import Paper60.CurvePicardFaithfulness
import Paper60.CurveQuotientGenus
import Paper60.Gamma0ThirtySevenExceptional
import Paper60.Yang37
import Paper60.Yang37Exact
import Paper60.Level63CanonicalDiamond
import Paper60.Level63CanonicalFaithful
import Paper60.Level63CanonicalCoordinates
import Paper60.Level63CuspCanonicalDivisor
import Paper60.Level63CanonicalDifferentials
import Paper60.Level63CanonicalDifferentialsCusps
import Paper60.Level63EtaUThree
import Paper60.Level63HurwitzBound
import Paper60.Level63ModularIndex
import Paper60.Level63ProductRelations
import Paper60.Level63Criteria
import Paper60.Level63EtaForms
import Paper60.Level63ExactOrder
import Paper60.Level63Specialization
import Paper60.Level63HeckeAt127Vanishing
import Paper60.Hecke127Work.Result
import Paper60.Hecke127Diamond.Result
import Paper60.Hecke127Descent.Result
import Paper60.Level63HighEtaCertificate
import Paper60.Level63FrobeniusDescent
import Paper60.Level63ModelPermutations
import Paper60.Level63UpperBound
import Paper60.Level63UpperQExpansion
import Paper60.Levels
import Paper60.SectionThreeNewformConductors
import Paper60.SectionThreeOldformMultiplicity
import Paper60.Twists
import Paper60.Level63Elkies
import Paper60.Level63BaseOrder
import Paper60.Level63StructureTable
import Paper60.Level63BaseStructure
import Paper60.Level63Proposition91

-- Table 1 cases and the modular lifting criterion.
import Paper60.AutomorphismLiftingWork.Level36
import Paper60.AutomorphismLiftingWork.Level48
import Paper60.AutomorphismLiftingWork.Level49
import Paper60.AutomorphismLiftingWork.Level50
import Paper60.FullLevel.TableTwo
import Paper60.AutomorphismLiftingWork.Level64
import Paper60.AutomorphismLiftingWork.Level72
import Paper60.AutomorphismLiftingWork.FreeLift
import Paper60.AutomorphismLiftingWork.OrbifoldLift

-- Class-number bounds and the three square-free levels.
import Paper60.SectionSixClassNumbers.Lemma65
import Paper60.SectionSixClassNumbers.IntegerTail
import Paper60.SectionSixClassNumbers.SquarefreeSlice

-- Modularity criterion, class-number checker, and local CM estimates.
import Paper60.CMScanWork.MarkedIff
import Paper60.CMScanWork.ReducedLoop
import Paper60.CMScanWork.Primitive
import Paper60.CMScanWork.ExactClass
import Paper60.CMScanWork.WholeClass
import Paper60.CMScanWork.LocalMonotone
import Paper60.CMScanWork.OddOne
import Paper60.CMScanWork.OddTwo
import Paper60.CMScanWork.DyadicValues
import Paper60.CMScanWork.SplitDominates
import Paper60.CMScanWork.OddKappa
import Paper60.CMScanWork.DyadicKappa
import Paper60.CMScanWork.FirstTheta
import Paper60.CMScanWork.RatioEstimate
import Paper60.CMScanWork.RatioTail
import Paper60.CMScanWork.FiniteTheta
import Paper60.CMScanWork.Lemma67

import Paper60.IndependentWork.FirstFailure65.Result
import Paper60.IndependentWork.GammaOneFree.Result
import Paper60.IndependentWork.GenusEnumeration.Result
import Paper60.IndependentWork.HeckeInclusion.Result
import Paper60.IndependentWork.MixedLevelConjugacy.Result
import Paper60.IndependentWork.NonCMKernels.Result
import Paper60.IndependentWork.Normalizer65.Result
import Paper60.IndependentWork.SmallGenus.Result
import Paper60.IndependentWork.Trace105.Result

import Paper60.FullScanWork.Full68
import Paper60.FullScanWork.Full69Scan
import Paper60.FullScanWork.Product
import Paper60.FullScanWork.SmallFactors
import Paper60.FullScanWork.Tails
import Paper60.FullScanWork.Finite
import Paper60.FullScanWork.PrimePrune
import Paper60.FullScanWork.PowerPrune
import Paper60.FullScanWork.MaximumWitness
import Paper60.FullScanWork.DiscCoverage
import Paper60.FullScanWork.ClassFast
import Paper60.FullScanWork.LocalPositive
import Paper60.FullScanWork.UnitParity
import Paper60.FullScanWork.ScoreSound
import Paper60.FullScanWork.Prefix69
import Paper60.FullScanWork.All134
import Paper60.FullScanWork.Global69Bound
import Paper60.IndependentWork.Eta105Closure.Result
import Paper60.IndependentWork.Eta105Series.Result
import Paper60.IndependentWork.Eta105Assembly.Result
import Paper60.IndependentWork.EllipticKernelCount.Result
import Paper60.IndependentWork.MixedLevelCurves.Result
import Paper60.IndependentWork.SmallX1Models.Result

import Paper60.X13ModelWork.CompactDescent.Result
import Paper60.X13ModelWork.CuspDivisor.Result
import Paper60.X13ModelWork.SexticExtension.Result
import Paper60.X13ModelWork.DegreeAndGeneration.Result
import Paper60.X13ModelWork.AutomorphismBound.Result
import Paper60.X13ModelWork.Classification

import Paper60.OpenAILevel16Work.ModularCount

import Paper60.OpenAILevel16Work.Quintic

import Paper60.CharacterHeckeWork.ConductorLocal.Result

import Paper60.CharacterHeckeWork.EpsLocalId.Result

import Paper60.CharacterHeckeWork.Hecke510.Result

import Paper60.CharacterHeckeWork.Hecke630.Result

import Paper60.CharacterHeckeWork.Hecke840.Result

import Paper60.CharacterHeckeWork.Hecke720.Result

import Paper60.CharacterHeckeWork.Hecke1080.Result

import Paper60.CharacterHeckeWork.Hecke1440.Result

import Paper60.CharacterHeckeWork.Hecke6912.Result

import Paper60.CharacterHeckeWork.Hecke640.Result

import Paper60.CharacterHeckeWork.Hecke800.Result

import Paper60.CharacterHeckeWork.Hecke784.Result

import Paper60.CharacterHeckeWork.Hecke540.Result

import Paper60.CharacterHeckeWork.Hecke600.Result

import Paper60.CharacterHeckeWork.Hecke900.Result

import Paper60.CharacterHeckeWork.Hecke504.Result

import Paper60.CharacterHeckeWork.Hecke756.Result

import Paper60.CharacterHeckeWork.Hecke3072.Result

import Paper60.CharacterHeckeWork.Hecke972.Result

import Paper60.CharacterHeckeWork.Hecke567.Result

import Paper60.CharacterHeckeWork.Hecke570.Result

import Paper60.CharacterHeckeWork.ResidualLevelCoverage.Result

import Paper60.CharacterHeckeWork.ResidualTraceAssembly.Result

import Paper60.CharacterHeckeWork.CM504.Result
import Paper60.CharacterHeckeWork.CM510.Result
import Paper60.CharacterHeckeWork.CM540.Result
import Paper60.CharacterHeckeWork.CM567.Result
import Paper60.CharacterHeckeWork.CM570.Result
import Paper60.CharacterHeckeWork.CM600.Result
import Paper60.CharacterHeckeWork.CM630.Result
import Paper60.CharacterHeckeWork.CM840.Result
import Paper60.CharacterHeckeWork.CMInertKernel.Result
import Paper60.CharacterHeckeWork.CMResidualKernelBound.Result
import Paper60.CharacterHeckeWork.CMScore504.Result
import Paper60.CharacterHeckeWork.CMUniformFour.Result
import Paper60.OpenAILevel16Work.Model
import Paper60.OpenAILevel16Work.PolarCusp
import Paper60.OpenAILevel16Work.QuinticIdentity
import Paper60.OpenAILevel16Work.Classification
import Paper60.X18ModelWork.Classification
import Paper60.X20ModelWork.ModularCount
import Paper60.X20ModelWork.CyclicQuartic
import Paper60.CuspOrder
import Paper60.AtkinLiMinimality
import Paper60.CharacterHeckeWork.CM510.BadPrime
import Paper60.CharacterHeckeWork.CMNext.Result
import Paper60.CharacterHeckeWork.CMNext.GenusBound
import Paper60.CharacterHeckeWork.CMNext.LocalConductor
import Paper60.CMBridgeWork.OldMultiplicity.Result
import Paper60.CMBridgeWork.LocalCharacterCount.Result
import Paper60.CMBridgeWork.CMThetaForms.Result
import Paper60.CMBridgeWork.BridgeAssembly.Result
import Paper60.CMBridgeWork.DimensionBridge.Result
import Paper60.CMBridgeWork.EvenCharacterTypes.Result
import Paper60.IndependentWork.HeckeChainDecomposition.Result
import Paper60.IndependentWork.HeckeChainsArithmetic.Result

-- Reviewed standalone cases.
import Paper60.ExceptionalPositiveWork.Five
import Paper60.NextCountsWork.FiveCounts
import Paper60.NextCountsWork.Level21
import Paper60.NextCountsWork.Level24A
import Paper60.NextCountsWork.Level24B
import Paper60.ClaudeWork.Corollary105
import Paper60.X20ModelWork.Classification
import Paper60.X21HyperellipticWork.Classification
import Paper60.NearHurwitzWork.Level28
import Paper60.NearHurwitzWork.Level32
import Paper60.NearHurwitzWork.Level40a
import Paper60.NearHurwitzWork.Level40b
import Paper60.NearHurwitzWork.Level45
import Paper60.NearHurwitzWork.Level54
import Paper60.NearHurwitzWork.Level96
import Paper60.NearHurwitzWork.Level75
import Paper60.NearHurwitzWork.Row39Full
import Paper60.NearHurwitzWork.Level144
import Paper60.NearHurwitzWork.Level192
import Paper60.SectionSeven.SmallLevels
import Paper60.ClaudeWork.CorollaryX1Small
import Paper60.SectionSeven.LargeLevels
import Paper60.SectionSeven.Genus
import Paper60.SectionSeven.Trace204
import Paper60.SectionSeven.MediumTrace
import Paper60.SectionSeven.CM
import Paper60.SectionSeven.Reduction
import Paper60.SectionSeven.X1
import Paper60.SectionSeven.Check222
import Paper60.SectionSeven.TraceTransfer
import Paper60.SectionEight.PointCount
import Paper60.SectionSeven.Coverage
import Paper60.CMBridgeWork.OddCharacterCount
import Paper60.CMBridgeWork.ThetaMultiplicity
import Paper60.CMBridgeWork.RibetReduction
import Paper60.CMBridgeWork.RibetBound
import Paper60.CMBridgeWork.RibetModulus
import Paper60.CMBridgeWork.RibetEuler
import Paper60.SectionSeven.Ribet
import Paper60.SectionSeven.ResidualCoverage
import Paper60.SectionEight.X1Covers
import Paper60.SectionEight.X1Fields
import Paper60.SectionEight.X1Descent
import Paper60.NearHurwitzWork.RefineHurwitz
import Paper60.CMBridgeWork.RibetRestriction
import Paper60.CMBridgeWork.RibetRay
import Paper60.CMBridgeWork.ThetaForwardCusps
import Paper60.SectionSeven.ExtraCoverage
import Paper60.SectionSeven.ResidualTraceFormula
import Paper60.SectionEight.Central21
import Paper60.SectionEight.Central24
import Paper60.SectionEight.Central80
import Paper60.SectionEight.DiamondClassification
import Paper60.SectionEight.ThirtySixConjugates
import Paper60.SectionEight.ThirtyFour
import Paper60.SectionEight.ThirtyDescent
import Paper60.SectionSeven.Brandt.Coverage
import Paper60.CMBridgeWork.RibetField
import Paper60.CMBridgeWork.RibetRamification
import Paper60.Row30.Tower
import Paper60.Row33.Classification
import Paper60.Row32.Classification
import Paper60.Row40.Classification
-- Includes the minus-space vanishing used by the FLT companion in CheckRow16.
import Paper60.Row40Hecke.Result
import Paper60.Row45.Classification
import Paper60.Row48Hecke.Assembly
import Paper60.Row72Hecke.Assembly
import Paper60.Row96Hecke.Assembly
import Paper60.X0Aut.Level96
import Paper60.X0Aut.Cusps96
import Paper60.X0Aut.Core96
import Paper60.X0Aut.Exclude320
import Paper60.X0Aut.Signature96
import Paper60.X0Batch.Level64
import Paper60.X0Batch.Level144
import Paper60.X0Batch.Level128
import Paper60.X0Batch.Section8a
import Paper60.X0Batch.Ramified60
import Paper60.X0Batch.Cover69
import Paper60.X0Batch.Cover120
import Paper60.Table1Row21.Assembly
import Paper60.Table1Row22.Assembly
import Paper60.Table1Row33.Assembly
import Paper60.CMBridgeWork.ThetaTransformation
import Paper60.CMBridgeWork.RayArtin
import Paper60.CMBridgeWork.RaySplit
import Paper60.CMBridgeWork.RayConductor
import Paper60.CMBridgeWork.RayRecover
import Paper60.CMBridgeWork.RayQuotient
import Paper60.CMBridgeWork.RaySupport
import Paper60.CMBridgeWork.ThetaLower
import Paper60.CMBridgeWork.ThetaPrimitiveLevel
import Paper60.CMBridgeWork.RayResidual
import Paper60.CMBridgeWork.ThetaMatch
import Paper60.CMBridgeWork.ThetaExponents
import Paper60.CMBridgeWork.ThetaNewAt
import Paper60.CMBridgeWork.ThetaLevelSupport
import Paper60.CMBridgeWork.ThetaDirect
import Paper60.CMBridgeWork.ThetaLevelDual
import Paper60.CMBridgeWork.ThetaLevelFourier
import Paper60.CMBridgeWork.ThetaLevel
import Paper60.CMBridgeWork.ThetaPetersson
import Paper60.CMBridgeWork.ThetaExactLevel
import Paper60.CMBridgeWork.TraceUnit
import Paper60.OpusFour.All
import Paper60.OpusBases.All
import Paper60.OpusBases.After56.All
import Paper60.OpusBases.Genus4.All
import Paper60.OpusBases.T1R7.All
import Paper60.OpusBases.X60.All
import Paper60.OpusBases.W2.All
import Paper60.OpusBases.W29.Full
import Paper60.OpusBases.W31.Full
import Paper60.OpusBases.X61.Classification
import Paper60.OpusBases.T1R4.Classification
import Paper60.OpusBases.T1R5.Classification
import Paper60.OpusBases.X43.Classification
import Paper60.OpusBases.X34.Classification
import Paper60.OpusBases.X57.Classification
import Paper60.OpusBases.T1R3.Classification
import Paper60.OpusBases.X100.Classification
import Paper60.OpusBases.X80.Classification
import Paper60.OpusBases.X98.Classification
import Paper60.OpusBases.T1R12.Classification
import Paper60.OpusBases.T1R27.Classification
import Paper60.OpusBases.T1R9.Classification
import Paper60.OpusBases.T1R19.Hecke
import Paper60.X84Hecke.Result
import Paper60.OpusBases.T1R32.Hecke
import Paper60.X0Aut.CoreInvolution96
import Paper60.X0Aut.Grid96.Result
import Paper60.BasesIntegration
