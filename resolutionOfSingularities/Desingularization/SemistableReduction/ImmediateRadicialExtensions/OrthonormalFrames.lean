import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ResiduallyIndependentFamily
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlgClosedValuedExistence
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinates
import Desingularization.SemistableReduction.TaylorPolydiscs.ReductionInputs
import Desingularization.SemistableReduction.TaylorPolydiscs.BigExtensionOfTensorNorm
import Desingularization.SemistableReduction.InitialFrames.InitialFrames
import Desingularization.SemistableReduction.TaylorPolydiscs.OrthonormalityAndHullConditions
import Desingularization.SemistableReduction.DerivationLifting.FormalFlowAndFiberProperties
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.Amalgamation
import Desingularization.SemistableReduction.InitialFrames.HullTransport
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.GaussFieldTaylorMaps
import Desingularization.SemistableReduction.TaylorPolydiscs.PropertyImplications
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MaximalImmediateExtension
import Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasis
import Desingularization.SemistableReduction.InitialFrames.AmalgamationPBasis
import Desingularization.SemistableReduction.InitialFrames.BoundedSeriesCompletedField
import Desingularization.SemistableReduction.InitialFrames.FieldData
import Desingularization.SemistableReduction.TaylorPolydiscs.TangentSystemFiberSystem
import Desingularization.SemistableReduction.PthRootSeries.PthRootCharts
import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberExtensionOfPthRootChart
import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberExtension
import Desingularization.SemistableReduction.PthRootSeries.SeparatingBasisOfIntermediateField
import Desingularization.SemistableReduction.InitialFrames.LayerFieldData
import Desingularization.SemistableReduction.TaylorPolydiscs.UniqueTaylorMap
import Desingularization.SemistableReduction.TaylorPolydiscs.SmallExtensionIsometry
import Desingularization.SemistableReduction.InitialFrames.TaylorExpansionOfTowers
import Desingularization.SemistableReduction.InitialFrames.TaylorDataLayers
import Desingularization.SemistableReduction.InitialFrames.TriangularConjugation
import Desingularization.SemistableReduction.OrthonormalFrames.IntegralityMultipliers
import Desingularization.SemistableReduction.InitialFrames.BaseChangeOfNormOneRetraction
import Desingularization.SemistableReduction.InitialFrames.OrthonormalTaylorExpansion
import Desingularization.SemistableReduction.InitialFrames.BlockNormByCoefficients
import Desingularization.SemistableReduction.InitialFrames.DeckTransformationPoints
import Desingularization.SemistableReduction.InitialFrames.TaylorExpansionState
import Desingularization.SemistableReduction.InitialFrames.LayerProjectionSurjective
import Desingularization.SemistableReduction.InitialFrames.TowerInvariantFactors
import Desingularization.SemistableReduction.InitialFrames.AutomorphismLift
import Desingularization.SemistableReduction.InitialFrames.HenselApproximation
import Desingularization.SemistableReduction.InitialFrames.SmoothModelHull
import Desingularization.SemistableReduction.InitialFrames.CountableFieldHull
import Desingularization.SemistableReduction.InitialFrames.IndependentCoordinates
import Desingularization.SemistableReduction.InitialFrames.IsometricTowerLevel
import Desingularization.SemistableReduction.InitialFrames.UniquenessDisplacement
import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalFlagExistence
import Desingularization.SemistableReduction.OrthonormalFrames.TaylorPoints
import Desingularization.SemistableReduction.InitialFrames.FlagInvariantOfIso
import Desingularization.SemistableReduction.OrthonormalFrames.ReductionFiniteOfLarge
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.IntegralCoordinateDegree
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparableDenseOrthonormalFamily
import Desingularization.SemistableReduction.TaylorPolydiscs.LeadingFormClosure
import Desingularization.SemistableReduction.InitialFrames.UniqueTaylorMap
import Desingularization.SemistableReduction.OrthonormalFrames.KernelIdempotentRelation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TateDivision
import Desingularization.SemistableReduction.InitialFrames.EtalePresentation
import Desingularization.SemistableReduction.InitialFrames.PBasisMonomialIndependence
import Desingularization.SemistableReduction.InitialFrames.FrameExtension
import Desingularization.SemistableReduction.InitialFrames.DatumExistence
import Desingularization.SemistableReduction.InitialFrames.LevelTaylorMap
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatum
import Desingularization.SemistableReduction.TaylorPolydiscs.TowerFactorizationOfDeckGroupBreaks
import Desingularization.SemistableReduction.InitialFrames.HomogeneousPolydisc
import Desingularization.SemistableReduction.InitialFrames.FiberNormLevelInvariance
import Desingularization.SemistableReduction.InitialFrames.FiberNormAtOrigin
import Desingularization.SemistableReduction.InitialFrames.FiberNormHull
import Desingularization.SemistableReduction.InitialFrames.CoeffFieldIsometry
import Desingularization.SemistableReduction.InitialFrames.UnitBallPointExtension
import Desingularization.SemistableReduction.InitialFrames.FiniteTatePresentation
import Desingularization.SemistableReduction.OrthonormalFrames.MinpolyConjugateRoots
import Desingularization.SemistableReduction.OrthonormalFrames.MinpolyMemTate
import Desingularization.SemistableReduction.OrthonormalFrames.MinpolyTateIntegrality
import Desingularization.SemistableReduction.InitialFrames.ConjugateHullPoint
import Desingularization.SemistableReduction.InitialFrames.TaylorPointOrigin
import Desingularization.CompleteValuedFields.FiniteSeparableZerosPerfect
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.InfinitePerfectField
import Desingularization.SemistableReduction.TaylorPolydiscs.DeckGroupBreaks
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OrderPAutomorphisms
import Desingularization.SemistableReduction.TaylorPolydiscs.UltralimitExistence
import Desingularization.SemistableReduction.TaylorPolydiscs.AlmostOrthonormalPBasis
import Desingularization.SemistableReduction.TaylorPolydiscs.FiniteFiberOrTowerLevels
import Desingularization.SemistableReduction.TaylorPolydiscs.IntegralInverseFunction
import Desingularization.SemistableReduction.TaylorPolydiscs.WitnessGap
import Desingularization.SemistableReduction.TaylorPolydiscs.WitnessIndependence
import Desingularization.SemistableReduction.TaylorPolydiscs.ConnectedTensorSpectrum
import Desingularization.SemistableReduction.TaylorPolydiscs.SeparatedPoints
import Desingularization.SemistableReduction.AdditivePolynomials.WoundProperties
import Desingularization.SemistableReduction.InitialFrames.FiniteZeroPairs
import Desingularization.SemistableReduction.TaylorPolydiscs.TowerLevels
import Desingularization.SemistableReduction.LevelSubgroups.ReductionProperties
import Desingularization.SemistableReduction.LevelSubgroups.DeckExtensionProperties
import Desingularization.SemistableReduction.LevelSubgroups.FiberPointHomogeneity
import Desingularization.SemistableReduction.LevelSubgroups.FiberHomogeneity
import Desingularization.HahnEmbedding.LeadingTermGraph
import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFramesAfterBaseChange
import Desingularization.SemistableReduction.LevelSubgroups.DeckOfSameFiberNorm
import Desingularization.SemistableReduction.LevelSubgroups.LevelDeckProperties
import Desingularization.SemistableReduction.LevelSubgroups.FrameSettingOfTangentSetting
import Desingularization.SemistableReduction.LevelSubgroups.CountableResiduePointsOfHull
import Desingularization.SemistableReduction.OrthonormalFrames.TensorIsometry
import Desingularization.SemistableReduction.LevelSubgroups.DeckExtensionOfTaylorMap
import Desingularization.SemistableReduction.LevelSubgroups.BoundedHasseDerivatives
import Desingularization.SemistableReduction.LevelSubgroups.DeckValuesSameFiber
import Desingularization.SemistableReduction.LevelSubgroups.FullLevelProperties
import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupActionExistence
import Desingularization.SemistableReduction.LevelSubgroups.ResidueClassesAreDecks
import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupOfResidueClasses
import Desingularization.SemistableReduction.LevelSubgroups.AdaptedSetOfDeckGroup
import Desingularization.SemistableReduction.LevelSubgroups.PolynomialActionOfDeckGroup
import Desingularization.SemistableReduction.LevelSubgroups.ApproxSubringAffinoid
import Desingularization.SemistableReduction.LevelSubgroups.ActionOnGoodPoints
import Desingularization.SemistableReduction.LevelSubgroups.ResidueTransitionMatrix
import Desingularization.SemistableReduction.LevelSubgroups.EchelonBasisExistence
import Desingularization.SemistableReduction.LevelSubgroups.SeparableSpecialization
import Desingularization.SemistableReduction.LevelSubgroups.CanonicalSubgroupSepClosed
import Desingularization.SemistableReduction.LevelSubgroups.CanonicalSubgroupPBasis
import Desingularization.SemistableReduction.LevelSubgroups.TriangularActionOnEchelonBasis
import Desingularization.SemistableReduction.LevelSubgroups.NonemptySettingOfAffinoid
import Desingularization.SemistableReduction.LevelSubgroups.PolynomialFamiliesFromFlows
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlgClosedValuedFields
import Desingularization.SemistableReduction.PthRootSeries.OverconvergenceOfAlmostInvariant
import Desingularization.SemistableReduction.WeightedGaussCompletion.WeightedGaussCompletion
import Desingularization.SemistableReduction.WeightedGaussCompletion.EmbeddingPairInvariance
import Desingularization.SemistableReduction.AdditivePolynomials.TensorNormFromSeparable
import Desingularization.SemistableReduction.WeightedGaussCompletion.FrameInvarianceProperties
import Desingularization.SemistableReduction.AdditivePolynomials.UnitriangularTowerBases
import Desingularization.SemistableReduction.AdditivePolynomials.StabilizerCharacters
import Desingularization.SemistableReduction.WeightedGaussCompletion.EmbeddingPairApproximation
import Desingularization.SemistableReduction.WeightedGaussCompletion.FrameDescent
import Desingularization.SemistableReduction.WeightedGaussCompletion.EtaleFrameProperties
import Desingularization.SemistableReduction.WeightedGaussCompletion.WoundInvariance
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseOrthonormalFamily
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialSolutionLattice
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FiniteBestApproximation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.BestApproximation
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AdditivePolynomialEqualDegree
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AdditivePolynomialDistance
import Desingularization.SemistableReduction.WeightedGaussCompletion.FrameOverEtaleExtension
import Desingularization.SemistableReduction.DerivationLifting.ArcCriterionAndLeafDisc
import Desingularization.SemistableReduction.AdditivePolynomials.WoundUnitriangularNorm
import Desingularization.SemistableReduction.WeightedGaussCompletion.FiniteOrbitsOfWoundStabilizer
import Desingularization.SemistableReduction.FiniteResidueOrbits.FiniteOrbitsOnResidueClasses
import Desingularization.SemistableReduction.WeightedGaussCompletion.OrbitAndCoordinateProperties
import Desingularization.SemistableReduction.OrthonormalFrames.NonAbhyankarPolynomialFamily
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ValuedFunctionFieldTrdegBound
universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps

theorem exists_graded_pBasis (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsGradedPBasis.{u} k iF p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.exists_residuallyIndependent_family.{u} k iF iA p iP iC
theorem exists_almostOrthogonal_pBasis (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsAlmostOrthogonalPBasis.{u} k iF p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.AlgClosedValuedFields.existsAlmostOrthogonalPBasis.{u} k iF iA p iP iC
theorem exists_taylorMapWithHasseBound (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsTaylorMapWithHasseBound.{u} k iF p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.AlgClosedValuedFields.existsTaylorMapWithHasseBound.{u} k iF iA p iP iC
theorem exists_virtualCoordinates (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsVirtualCoordinates.{u} k iF p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.existsVirtualCoordinates_of_existsTaylorMap.{u} k iF iA p iP iC (exists_almostOrthogonal_pBasis.{u} k p) (exists_taylorMapWithHasseBound.{u} k p)
theorem smallExtension_embeds (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.SmallExtensionEmbeds.{u} :=
  Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.smallExtensionEmbeds.{u}
theorem exists_big_extension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.ExistsBigExtension.{u} k iF :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.existsBigExtension_of_smallExtensionEmbeds.{u} k iF (smallExtension_embeds.{u} k p)
theorem exists_initial_frame (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsInitialFrame.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsInitialFrame_of_existsBigExtension.{u} k iF iA p (exists_graded_pBasis.{u} k p) (exists_virtualCoordinates.{u} k p) (exists_big_extension.{u} k p)
theorem has_terminal_tower_level (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.HasTerminalTowerLevel.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.hasTerminalTowerLevel.{u} k iF p
theorem exists_hull_over (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsHullOver.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.existsHullOver.{u} k iF iA p iP iC
theorem fiber_polydisc_in_models (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.FiberIsUniversalPolydisc.{u} k iF p :=
  @Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemCriteria.fiberPolydiscInModels.{u} k iF iA p iP iC
theorem amalgamationProperty_of_perfectBaseField (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u} :=
  Desingularization.SemistableReduction.AlgClosedValuedFields.amalgamationProperty.{u}
theorem exists_hull_extension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsHullExtension.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsHullExtension_of_existsHullOver.{u} k iF iA p iP iC (exists_hull_over.{u} k p) (fiber_polydisc_in_models.{u} k p) (amalgamationProperty_of_perfectBaseField.{u} k p) (exists_big_extension.{u} k p)
theorem exists_gauss_frame (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists.{u} k iF p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus.exists_gaussField_taylorMap.{u} k iF iA p iP iC
theorem exists_automorphism_extension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.ExistsTowerFieldMap.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.existsTowerFieldMap.{u} k iF iA p iP iC
theorem towerProperties (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.TowerProperties.{u} p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.towerProperties.{u} p iP
theorem exists_maximalImmediateExtension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsMaximalImmediateExtension.{u} :=
  Desingularization.SemistableReduction.AlgClosedValuedFields.existsMaximalImmediateExtension.{u}
theorem orthonormalPBasis_properties (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.OrthonormalPBasisTransfer.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.orthonormalPBasisTransfer.{u} p iP
theorem amalgamationPBasis (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.AmalgamationPBasis.{u} p :=
  @Desingularization.SemistableReduction.AffinoidFrames.amalgamationPBasis_of_orthonormalPBasisProperties.{u} p (orthonormalPBasis_properties.{u} k p)
theorem boundedSeriesCompletedField_exists (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.BoundedSeriesCompletedFieldExists.{u} p :=
  @Desingularization.SemistableReduction.AffinoidFrames.boundedSeriesCompletedFieldExists.{u} p iP
theorem fieldData_exists (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.FieldDataExists.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.fieldDataExists.{u} k iF iA p iP iC (exists_gauss_frame.{u} k p) (exists_automorphism_extension.{u} k p) (towerProperties.{u} k p) (exists_maximalImmediateExtension.{u} k p) (orthonormalPBasis_properties.{u} k p) (amalgamationPBasis.{u} k p) (boundedSeriesCompletedField_exists.{u} k p) (amalgamationProperty_of_perfectBaseField.{u} k p) (exists_big_extension.{u} k p)
theorem tangentSystem_isFiberSystem (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.VirtualCoordinatesAreUniversalPolydiscFibers.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.tangentSystemIsFiberSystem.{u} k iF p iP
theorem fiberSystem_baseChange_volume (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFiberBaseChangeAndVolume.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.fiberSystemBaseChangeVolume.{u} k iF p iP
theorem exists_pthRootChart (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsPthRootChart.{u} k iF p :=
  @Desingularization.SemistableReduction.ArtinSchreierDiscs.existsPthRootChart.{u} k iF iA p iP iC
theorem fiberSystem_homogeneous (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFiberIsHomogeneous.{u} k iF :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.fiberSystemHomogeneous.{u} k iF iA p iP iC
theorem exists_radicialFiberExtension_of_pthRoot (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemExtendsAlongPthRoot.{u} k iF p :=
  @Desingularization.SemistableReduction.ArtinSchreierDiscs.existsRadicialFiberExtensionOfPthRoot_of_pthRootChart.{u} k iF iA p iP iC (exists_pthRootChart.{u} k p) (fiberSystem_homogeneous.{u} k p)
theorem exists_radicialFiberExtension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.ArtinSchreierDiscs.FiberSystemExtendsAlongPurelyInseparable.{u} k iF p :=
  @Desingularization.SemistableReduction.ArtinSchreierDiscs.existsRadicialFiberExtension_of_pthRoot.{u} k iF iA p iP iC (exists_radicialFiberExtension_of_pthRoot.{u} k p) (fiberSystem_baseChange_volume.{u} k p)
theorem exists_separatingBasis_of_intermediate (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.ArtinSchreierDiscs.ExistsSeparatingBasisOfIntermediate.{u} k iF p :=
  @Desingularization.SemistableReduction.ArtinSchreierDiscs.existsSeparatingBasisOfIntermediate_of_perfectBaseField.{u} k iF iA p iP iC
theorem exists_layerFieldData (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsLayerFieldData.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsLayerFieldData.{u} k iF iA p iP iC (tangentSystem_isFiberSystem.{u} k p) (fiberSystem_baseChange_volume.{u} k p) (exists_radicialFiberExtension.{u} k p) (exists_separatingBasis_of_intermediate.{u} k p) (exists_virtualCoordinates.{u} k p)
theorem existsUnique_taylorMap (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.existsUniqueTaylorMap.{u} p iP
theorem taylorPolydiscGeneric_isFiberSystem (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.GenericTaylorPolydiscIsFiber.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.taylorPolydiscGenericIsFiberSystem.{u} k iF iA p iP iC
theorem isometry_extends (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.IsometryExtends.{u} :=
  Desingularization.SemistableReduction.UniversalPolydiscs.isometryExtends.{u}
theorem taylorExpansion_preservesTower (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.TaylorExpansionPreservesTower.{u} p :=
  @Desingularization.SemistableReduction.AffinoidFrames.taylorExpansionPreservesTower_of_prime.{u} p iP
theorem exists_layer_of_fieldData (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsLayerOfFieldData.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsLayerOfFieldData_of_existsUniqueTaylorMap.{u} k iF iA p iP iC (existsUnique_taylorMap.{u} k p) (taylorPolydiscGeneric_isFiberSystem.{u} k p) (fiberSystem_baseChange_volume.{u} k p) (tangentSystem_isFiberSystem.{u} k p) (isometry_extends.{u} k p) (exists_separatingBasis_of_intermediate.{u} k p) (exists_radicialFiberExtension.{u} k p) (taylorExpansion_preservesTower.{u} k p)
theorem taylorData_exists (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.TaylorDataExists.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.taylorDataExists_of_existsLayerOfFieldData.{u} k iF iA p iP iC (exists_layerFieldData.{u} k p) (exists_layer_of_fieldData.{u} k p)
theorem stateConjugateTriangular (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.StateConjugateTriangular.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.stateConjugateTriangular_of_fiberSystem_of_separatingBasis.{u} k iF iA p iP iC (tangentSystem_isFiberSystem.{u} k p) (exists_separatingBasis_of_intermediate.{u} k p)
theorem exists_normOneRetraction (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.ExistsNormOneRetraction.{u} :=
  Desingularization.SemistableReduction.AffinoidFrames.existsNormOneRetraction.{u}
theorem stateBaseChange_exists (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.StateBaseChangeExists.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.stateBaseChangeExists_of_existsNormOneRetraction.{u} k iF iA p iP iC (exists_normOneRetraction.{u} k p)
theorem taylorDataPointConjugate (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.TaylorDataPointConjugate.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.taylorDataPointConjugate_of_isometryExtends.{u} k iF iA p iP iC (isometry_extends.{u} k p)
theorem orthonormalTaylorExpansion (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.OrthonormalTaylorExpansion.{u} :=
  Desingularization.SemistableReduction.AffinoidFrames.orthonormalTaylorExpansion.{u}
theorem blockNormByCoefficients (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.BlockNormByCoefficients.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.blockNormByCoefficients_of_orthonormalTaylorExpansion.{u} k iF iA p iP iC (orthonormalTaylorExpansion.{u} k p)
theorem pointsDifferByDeck (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.PointsDifferByDeck.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.pointsDifferByDeck_of_towerProperties.{u} k iF iA p iP iC (towerProperties.{u} k p)
theorem taylorExpansion_preservesState (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.TaylorExpansionPreservesState.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.taylorExpansionPreservesState.{u} k iF iA p iP iC (stateConjugateTriangular.{u} k p) (stateBaseChange_exists.{u} k p) (taylorDataPointConjugate.{u} k p) (towerProperties.{u} k p) (isometry_extends.{u} k p) (blockNormByCoefficients.{u} k p) (pointsDifferByDeck.{u} k p)
theorem layersProjection_surjective (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.LayersProjectionSurjective.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.layersProjectionSurjective_of_towerProperties.{u} k iF iA p iP iC (towerProperties.{u} k p)
theorem towerInvariantFactors (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.TowerInvariantFactors.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.towerInvariantFactors.{u} k iF iA p iP iC (towerProperties.{u} k p)
theorem layers_haveAutomorphismLift (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.LayersHaveAutomorphismLift.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.layersHaveAutomorphismLift_of_towerInvariantFactors.{u} k iF iA p iP iC (towerInvariantFactors.{u} k p) (towerProperties.{u} k p) (stateBaseChange_exists.{u} k p) (stateConjugateTriangular.{u} k p) (tangentSystem_isFiberSystem.{u} k p) (fiberSystem_baseChange_volume.{u} k p)
theorem layers_haveHenselApproximation (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.LayersHaveHenselApproximation.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.layersHaveHenselApproximation_of_perfect.{u} k iF iA p iP iC
theorem exists_smoothModelHull (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsSmoothModelHull.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsSmoothModelHull_of_taylorDataPointConjugate.{u} k iF iA p iP iC (taylorDataPointConjugate.{u} k p) (fiber_polydisc_in_models.{u} k p) (orthonormalTaylorExpansion.{u} k p)
theorem exists_countableFullFieldHull (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsCountableFullFieldHull.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.exists_countableFullFieldHull.{u} k iF iA p iP iC (exists_virtualCoordinates.{u} k p) (exists_separatingBasis_of_intermediate.{u} k p) (taylorDataPointConjugate.{u} k p) (fiber_polydisc_in_models.{u} k p) (tangentSystem_isFiberSystem.{u} k p) (fiberSystem_homogeneous.{u} k p)
theorem fullHulls_haveIndependentCoordinates (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.FullHullsHaveIndependentCoordinates.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.fullHullsHaveIndependentCoordinates.{u} k iF iA p iP iC
theorem exists_isometricTowerLevel (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsIsometricTowerLevel.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsIsometricTowerLevel_of_hulls.{u} k iF iA p iP iC (exists_hull_extension.{u} k p) (fieldData_exists.{u} k p) (taylorData_exists.{u} k p) (taylorExpansion_preservesState.{u} k p) (layersProjection_surjective.{u} k p) (layers_haveAutomorphismLift.{u} k p) (layers_haveHenselApproximation.{u} k p) (exists_smoothModelHull.{u} k p) (exists_countableFullFieldHull.{u} k p) (fullHulls_haveIndependentCoordinates.{u} k p)
theorem taylorMap_uniqueness_displacement (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.taylorMapUniquenessDisplacement.{u} p iP
theorem all_orthonormal (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.AllOrthonormal.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.allOrthonormal_of_taylorMapUniquenessDisplacement.{u} k iF iA p iP iC (existsUnique_taylorMap.{u} k p) (taylorMap_uniqueness_displacement.{u} k p)
theorem exists_orthonormal_flag (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsOrthonormalFlag.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsOrthonormalFlag_of_charP.{u} k iF iA p iP iC
theorem finite_of_unipotent_action (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.FiniteOfUnipotentAction.{u} :=
  Desingularization.SemistableReduction.AffinoidFrames.finiteOfUnipotentAction.{u}
theorem taylor_factors (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.TaylorFactors.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.taylorFactors_of_existsUniqueTaylorMap.{u} k iF iA p iP iC (existsUnique_taylorMap.{u} k p)
theorem flag_invariant_of_iso (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.FlagInvariantOfIso.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.flagInvariantOfIso_of_taylorFactors.{u} k iF iA p iP iC (taylor_factors.{u} k p)
theorem restriction_isometric (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.RestrictionIsometric.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.restrictionIsometric_of_existsUniqueTaylorMap.{u} k iF iA p iP iC (existsUnique_taylorMap.{u} k p)
theorem reduction_finite_of_large (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ReductionFiniteOfLarge.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.reductionFiniteOfLarge.{u} k iF iA p iP iC (finite_of_unipotent_action.{u} k p) (flag_invariant_of_iso.{u} k p) (restriction_isometric.{u} k p) (isometry_extends.{u} k p) (exists_big_extension.{u} k p)
theorem ambient_algebraically_closed (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u} :=
  Desingularization.SemistableReduction.AlgClosedValuedFields.exists_ambient_algClosed_valuedField.{u}
theorem integral_coordinate_degree_bound (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.IntegralCoordinateDegreeBound.{u} p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.integralCoordinateDegreeBound.{u} p iP
theorem exists_dense_orthonormal_family_of_separable (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsDenseOrthonormalFamilyOfSeparable.{u} p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.existsDenseOrthonormalFamilyOfSeparable_of_degreeBound.{u} p iP (ambient_algebraically_closed.{u} k p) (integral_coordinate_degree_bound.{u} k p)
theorem mem_closure_polynomials_of_leading_forms (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.MemClosurePolynomialsOfLeadingForms.{u} :=
  Desingularization.SemistableReduction.UniversalPolydiscs.memClosurePolynomialsOfLeadingForms.{u}
theorem tate_decomposition_of_flag (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.TateDecompositionOfFlag.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.tateDecompositionOfFlag_of_existsUniqueTaylorMap.{u} k iF iA p iP iC (existsUnique_taylorMap.{u} k p) (isometry_extends.{u} k p) (exists_dense_orthonormal_family_of_separable.{u} k p) (mem_closure_polynomials_of_leading_forms.{u} k p)
theorem kernel_idempotent_relation (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.KernelIdempotentRelation.{u} p :=
  @Desingularization.SemistableReduction.AffinoidFrames.kernelIdempotentRelation.{u} p iP
theorem tate_division_with_bounds (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.TateDivisionWithBounds.{u} :=
  Desingularization.SemistableReduction.AlgClosedValuedFields.tateDivisionWithBounds.{u}
theorem exists_etale_presentation (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.ExistsEtalePresentation.{u} p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsEtalePresentation.{u} p iP
theorem pBasis_monomials_independent (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.PBasisMonomialsIndependent.{u} p :=
  @Desingularization.SemistableReduction.AffinoidFrames.pBasisMonomialsIndependent.{u} p iP
theorem frame_extension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.FrameExtension.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.frameExtension_of_kernelIdempotentRelation.{u} k iF iA p iP iC (exists_orthonormal_flag.{u} k p) (kernel_idempotent_relation.{u} k p) (tate_division_with_bounds.{u} k p) (exists_etale_presentation.{u} k p) (pBasis_monomials_independent.{u} k p)
theorem exists_orthonormal_frame_extending (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsOrthonormalFrameExtending.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsOrthonormalFrameExtending_of_frameExtension.{u} k iF iA p iP iC (all_orthonormal.{u} k p) (exists_orthonormal_flag.{u} k p) (reduction_finite_of_large.{u} k p) (tate_decomposition_of_flag.{u} k p) (frame_extension.{u} k p) (restriction_isometric.{u} k p)
theorem exists_separable_relation_generators (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsSeparableRelationGenerators.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsSeparableRelationGenerators_of_restrictionIsometric.{u} k iF iA p iP iC (restriction_isometric.{u} k p)
theorem level_taylorMap_properties_invariant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.LevelTaylorMapProperties.{u} k iF p Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind.inv :=
  @Desingularization.SemistableReduction.AffinoidFrames.levelTaylorMapProperties.{u} k iF iA p iP iC Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind.inv
theorem exists_homogeneous_polydisc (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.ExistsHomogeneousPolydisc.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.existsHomogeneousPolydisc.{u} k iF iA p iP iC
theorem level_isHomogeneousPolydisc_invariant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.LevelIsHomogeneousPolydisc.{u} k iF p Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind.inv :=
  @Desingularization.SemistableReduction.AffinoidFrames.levelIsHomogeneousPolydisc_of_taylorMapProperties.{u} k iF iA p iP iC Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind.inv (level_taylorMap_properties_invariant.{u} k p) (exists_homogeneous_polydisc.{u} k p) (isometry_extends.{u} k p) (exists_big_extension.{u} k p)
theorem fiberNorm_invariant_under_isometry (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.FiberCombinationSupNormEqAtConjugatePoint.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.fiberNormInvariantUnderLevelFieldIsometry.{u} k iF iA p iP iC (exists_separatingBasis_of_intermediate.{u} k p) (tangentSystem_isFiberSystem.{u} k p) (fiberSystem_baseChange_volume.{u} k p) (fiberSystem_homogeneous.{u} k p)
theorem fiberNorm_at_origin_eq_levelNorm_invariant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.FiberCombinationSupNormEqLevelHullNorm.{u} k iF p Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind.inv :=
  @Desingularization.SemistableReduction.AffinoidFrames.fiberNormAtOriginEqLevelNorm_of_levelTaylorMapProperties.{u} k iF iA p iP iC Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind.inv (level_taylorMap_properties_invariant.{u} k p)
theorem fiberNorm_eq_hullSupNorm_invariant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.FiberCombinationSupNormEqHullSupNorm.{u} k iF p Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind.inv :=
  @Desingularization.SemistableReduction.AffinoidFrames.fiberNormEqHullSupNorm_of_fiberNormAtOrigin.{u} k iF iA p iP iC Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind.inv (fiberNorm_at_origin_eq_levelNorm_invariant.{u} k p) (restriction_isometric.{u} k p)
theorem fiberNorm_isometry_invariant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.FiberCombinationSupNormInvariantUnderCoeffIsometry.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.fiberNormInvariantUnderCoeffFieldIsometry.{u} k iF iA p iP iC (fiberNorm_invariant_under_isometry.{u} k p)
theorem exists_bounded_extension_of_unitBall_point (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ExistsBoundedExtensionOfUnitBallPoint.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.existsBoundedExtensionOfUnitBallPoint.{u} k iF iA p iP iC
theorem has_finite_tate_presentation (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.HasFiniteTatePresentation.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.hasFiniteTatePresentation_of_orthonormalFlag.{u} k iF iA p iP iC (exists_orthonormal_flag.{u} k p) (all_orthonormal.{u} k p) (reduction_finite_of_large.{u} k p) (tate_decomposition_of_flag.{u} k p)
theorem root_of_minpoly_conjugate (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.RootOfMinpolyConjugate.{u} p :=
  @Desingularization.SemistableReduction.AffinoidFrames.rootOfMinpolyConjugate_of_isometryExtends.{u} p iP (isometry_extends.{u} k p)
theorem minpoly_mem_tate (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.MinpolyMemTate.{u} :=
  Desingularization.SemistableReduction.AffinoidFrames.minpolyMemTate_of_memClosurePolynomialsOfLeadingForms.{u} (mem_closure_polynomials_of_leading_forms.{u} k p)
theorem minpoly_mem_tate_of_maximal (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AffinoidFrames.MinpolyMemTateOfMaximal.{u} p :=
  @Desingularization.SemistableReduction.AffinoidFrames.minpolyMemTateOfMaximal_of_isometryExtends.{u} p iP (isometry_extends.{u} k p) (exists_normOneRetraction.{u} k p)
theorem bounded_point_isConjugate_hull_point (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.BoundedPointIsConjugateHullPoint.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.boundedPointIsConjugateHullPoint_of_hasFiniteTatePresentation.{u} k iF iA p iP iC (has_finite_tate_presentation.{u} k p) (root_of_minpoly_conjugate.{u} k p) (minpoly_mem_tate.{u} k p) (minpoly_mem_tate_of_maximal.{u} k p) (boundedSeriesCompletedField_exists.{u} k p)
theorem forall_frame_ball (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ForallFrameBall.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.forallFrameBall.{u} k iF iA p iP iC (exists_bounded_extension_of_unitBall_point.{u} k p) (bounded_point_isConjugate_hull_point.{u} k p)
theorem taylor_points (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.TaylorPoints.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.taylorPoints_of_taylorMapUniquenessDisplacement.{u} k iF iA p iP iC (taylorMap_uniqueness_displacement.{u} k p)
theorem taylorPoint_eq_origin (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.TaylorPointEqOrigin.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.taylorPointEqOrigin_of_forallFrameBall.{u} k iF iA p iP iC (level_taylorMap_properties_invariant.{u} k p) (fiberNorm_invariant_under_isometry.{u} k p) (fiberNorm_eq_hullSupNorm_invariant.{u} k p) (fiberNorm_isometry_invariant.{u} k p) (forall_frame_ball.{u} k p) (taylor_points.{u} k p) (stateBaseChange_exists.{u} k p)
theorem finite_zeros (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u} :=
  @Desingularization.NonarchimedeanAnalysis.finiteSeparableCommonZeros_of_perfectBaseField.{u} k iF iA p iP iC
theorem exists_first_break (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p :=
  @Desingularization.NonarchimedeanAnalysis.orthoPBasisPreservedBySeparableAdjoin_of_prime.{u} p iP
theorem break_radius_estimate (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.NonarchimedeanAnalysis.Polydisc.SeparationExtendsBeyondOne.{u} k iF p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus.of_infinite_perfectField_of_charP.{u} k iF iA p iP iC (finite_zeros.{u} k p) (exists_first_break.{u} k p)
theorem deck_of_break (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.deckGroupBreaks.{u} k iF iA p iP iC
theorem orderP_aut_isTranslation (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.OrderPAutIsTranslation.{u} p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.orderPAutIsTranslation.{u} p iP
theorem exists_tower_quotient (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.ExistsTowerQuotient.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.existsTowerQuotient_of_orderPAutIsTranslation.{u} k iF iA p iP iC (orderP_aut_isTranslation.{u} k p)
theorem quotient_homogeneous (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.QuotientHomogeneous.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.quotientHomogeneous.{u} k iF iA p iP iC
theorem fibers_over_extensions (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.FiberThroughOriginOverExtensions.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.fibersOverExtensions.{u} k iF iA p iP iC
theorem exists_intersection_lattice (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.ExistsIntersectionLattice.{u} :=
  Desingularization.SemistableReduction.UniversalPolydiscs.existsIntersectionLattice.{u}
theorem linearly_compact (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.NonarchimedeanAnalysis.Polydisc.LinearlyCompact.{u} :=
  Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus.nonempty_iInter_closedIntegralCosets.{u}
theorem integral_inverse_function (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.IntegralInverseFunction.{u} :=
  Desingularization.SemistableReduction.UniversalPolydiscs.integralInverseFunction.{u}
theorem finite_fiber_or_tower_levels (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.FiniteFiberOrClosedSubfieldTower.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.finiteFiberOrTowerLevels_of_towerProperties.{u} k iF iA p iP iC (deck_of_break.{u} k p) (exists_tower_quotient.{u} k p) (quotient_homogeneous.{u} k p) (fibers_over_extensions.{u} k p) (towerProperties.{u} k p) (exists_automorphism_extension.{u} k p) (exists_intersection_lattice.{u} k p) (linearly_compact.{u} k p) (integral_inverse_function.{u} k p)
theorem graph_points_finite_separated (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.GraphPointsFiniteSeparated.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.graphPointsFiniteSeparated.{u} k iF iA p iP iC
theorem almostOrthonormal_pBasis_of_taylor_bound (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.AlmostOrthonormalPBasisOfTaylorBound.{u} p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.almostOrthonormalPBasisOfTaylorBound.{u} p iP
theorem almostOrthonormal_pBasis_over_gauss_point (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.AlmostOrthonormalPBasisOverGaussPoint.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.almostOrthonormalPBasisOverGaussPoint_of_integralInverseFunction.{u} k iF iA p iP iC (graph_points_finite_separated.{u} k p) (almostOrthonormal_pBasis_of_taylor_bound.{u} k p) (existsUnique_taylorMap.{u} k p) (integral_inverse_function.{u} k p)
theorem exists_witness_gap (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.ExistsWitnessGap.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.existsWitnessGap_of_graphPointsFiniteSeparated.{u} k iF p (graph_points_finite_separated.{u} k p) (almostOrthonormal_pBasis_over_gauss_point.{u} k p)
theorem witnessSet_clopen_of_gap (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.WitnessSetClopenOfGap.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.witnessSetClopenOfGap.{u} k iF iA p iP iC
theorem witness_independent_of_realization (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.UniversalPolydiscs.WitnessIndependentOfRealization.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.witnessIndependentOfRealization_of_graphPointsFiniteSeparated.{u} k iF iA p iP iC (graph_points_finite_separated.{u} k p) (amalgamationProperty_of_perfectBaseField.{u} k p) (ambient_algebraically_closed.{u} k p)
theorem clopen_contains_separable_locus (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus.ClopenContainsSeparableLocus.{u} p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.clopenContainsSeparableLocus.{u} k iF iA p iP iC
theorem finite_homogeneous_polydisc (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.NonarchimedeanAnalysis.Polydisc.FiberFiniteOfSeparated.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.of_towerLevels_witnessGap_separatedPoints.{u} k iF p iP iC (finite_fiber_or_tower_levels.{u} k p) (exists_witness_gap.{u} k p) (witnessSet_clopen_of_gap.{u} k p) (witness_independent_of_realization.{u} k p) (graph_points_finite_separated.{u} k p) (clopen_contains_separable_locus.{u} k p) (integral_inverse_function.{u} k p) (taylorMap_uniqueness_displacement.{u} k p)
theorem distance_bound_of_wound (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.DistanceBoundOfWound.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.distanceBoundOfWound.{u} p iP
theorem finite_zero_pairs_of_wound (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.FiniteZeroPairsOfWound.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.finiteZeroPairsOfWound_of_towerProperties.{u} k iF iA p iP iC (exists_separable_relation_generators.{u} k p) (level_taylorMap_properties_invariant.{u} k p) (level_isHomogeneousPolydisc_invariant.{u} k p) (taylorPoint_eq_origin.{u} k p) (exists_gauss_frame.{u} k p) (break_radius_estimate.{u} k p) (finite_homogeneous_polydisc.{u} k p) (distance_bound_of_wound.{u} k p) (towerProperties.{u} k p) (isometry_extends.{u} k p) (exists_big_extension.{u} k p)
theorem invariants_base_change (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.UniversalPolydiscs.InvariantsBaseChange.{u} p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.invariantsBaseChange.{u} p iP
theorem has_invariant_level_of_deck_finite (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.HasInvLevelOfDeckFinite.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.hasInvLevelOfDeckFinite_of_towerProperties.{u} k iF p iC (exists_tower_quotient.{u} k p) (invariants_base_change.{u} k p) (towerProperties.{u} k p)
theorem has_flat_level_of_finite_pairs (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.HasFlatLevelOfFinitePairs.{u} k iF p :=
  @Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria.hasFlatLevelOfFinitePairs_of_closed.{u} k iF iA p iP iC
theorem residue_constant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.ResidueConstant.{u} k iF p :=
  @Desingularization.SemistableReduction.AffinoidFrames.residueConstant_of_existsUniqueTaylorMap.{u} k iF iA p iP iC (existsUnique_taylorMap.{u} k p)
theorem poly_act_of_not_wound (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.PolyActOfNotWound.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.PolynomialActionCriteria.polyActOfNotWound_of_residueConstant_of_forallFrameBall.{u} k iF iA p iP iC (residue_constant.{u} k p) (forall_frame_ball.{u} k p)
theorem states_differ_by_triangular_aut (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.StatesDifferByTriangularAut.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.PolynomialActionCriteria.statesDifferByTriangularAut.{u} k iF iA p iP iC
theorem thick_of_radicial_subfield (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AlgClosedValuedFields.ThickOfRadicialSubfield.{u} k iF p :=
  @Desingularization.SemistableReduction.ArtinSchreierDiscs.thickOfRadicialSubfield_of_existsAlmostOrthogonalPBasis.{u} k iF iA p iP iC (exists_almostOrthogonal_pBasis.{u} k p)
theorem fiber_point_homogeneity (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.FibersPermutedByIsometries.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.fiberPointHomogeneity_of_statesDifferByTriangularAut.{u} k iF iA p iP iC (states_differ_by_triangular_aut.{u} k p) (exists_virtualCoordinates.{u} k p) (thick_of_radicial_subfield.{u} k p)
theorem fiber_homogeneity (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.FiberNormHomogeneity.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.fiberHomogeneity_of_fiberPointHomogeneity.{u} k iF iA p iP iC (tangentSystem_isFiberSystem.{u} k p) (fiberSystem_homogeneous.{u} k p) (states_differ_by_triangular_aut.{u} k p) (fiber_point_homogeneity.{u} k p)
theorem word_identity (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u} :=
  Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv.{u}
theorem has_analytic_frames_after_base_change (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.HasAnalyticFramesAfterBaseChange.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.hasAnalyticFramesAfterBaseChange_of_fiberHomogeneity.{u} k iF iA p iP iC (fiber_homogeneity.{u} k p) (word_identity.{u} k p)
theorem exists_deck_of_same_fiberNorm (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ExistsDeckTransformationOfSameFiberNorm.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.PolynomialActionCriteria.existsDeckOfSameFiberNorm.{u} k iF iA p iP iC
theorem forall_level_deck_properties (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.DeckTransformPropertiesAtAllLevels.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.deckTransformProperties_of_existsDeckOfSameBlockGeneric.{u} k iF iA p iP iC (fiber_homogeneity.{u} k p) (has_analytic_frames_after_base_change.{u} k p) (exists_deck_of_same_fiberNorm.{u} k p) (finite_zeros.{u} k p)
theorem exists_frameSetting_of_tangentSetting (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ExistsFrameSettingOfTangentSetting.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.existsFrameSettingOfTangentSetting_of_existsUniqueTaylorMap.{u} k iF iA p iP iC (existsUnique_taylorMap.{u} k p)
theorem residue_points_countable_of_hull (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ResiduePointsCountableOfHull.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.residuePointsCountableOfHull_of_taylorMapUniqueness.{u} k iF p iP (taylorMap_uniqueness_displacement.{u} k p) (word_identity.{u} k p)
theorem tensor_isometric (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.TensorIsometric.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AffinoidFrames.tensorIsometric.{u} k iF iA p iP iC
theorem exists_deck_extension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ExistsDeckExtension.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.existsDeckExtension_of_taylorMap.{u} k iF p iP iC (taylorMap_uniqueness_displacement.{u} k p) (existsUnique_taylorMap.{u} k p)
theorem level_taylor_properties_terminal (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.LevelTaylorProperties.{u} k iF p Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind.top :=
  @Desingularization.SemistableReduction.AnalyticFrames.levelTaylorProperties.{u} k iF iA p iP iC Desingularization.SemistableReduction.AffinoidFrames.DiscQuotientKind.top
theorem deck_countable (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.DeckValuesCharacterizeSameFiberNorm.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.deckValuesEqSameFiber_of_existsDeckExtension.{u} k iF iA p iP iC (exists_deck_extension.{u} k p) (level_taylor_properties_terminal.{u} k p) (fiber_point_homogeneity.{u} k p) (fiber_homogeneity.{u} k p) (states_differ_by_triangular_aut.{u} k p) (taylorMap_uniqueness_displacement.{u} k p) (isometry_extends.{u} k p) (exists_big_extension.{u} k p)
theorem terminal_level_properties (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.FullLevelProperties.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.fullLevelProperties_of_towerProperties.{u} k iF iA p iP iC (towerProperties.{u} k p)
theorem exists_deck_action (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ExistsDeckGroupAction.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.existsDeckGroupAction_of_deckExtension.{u} k iF iA p iP iC (exists_deck_extension.{u} k p) (deck_countable.{u} k p) (taylorMap_uniqueness_displacement.{u} k p) (existsUnique_taylorMap.{u} k p) (terminal_level_properties.{u} k p) (level_taylor_properties_terminal.{u} k p) (fiber_homogeneity.{u} k p)
theorem deck_closed (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ForallResidueClassesAreDecks.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.forallResidueClassesAreDecks_of_fullLevelProperties.{u} k iF iA p iP iC (fiber_point_homogeneity.{u} k p) (level_taylor_properties_terminal.{u} k p) (terminal_level_properties.{u} k p) (word_identity.{u} k p)
theorem deck_action_free (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ForallDeckGroupOfResidueClasses.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.forallDeckGroupOfResidueClasses_of_fullLevelProperties.{u} k iF iA p iP iC (isometry_extends.{u} k p) (terminal_level_properties.{u} k p)
theorem deck_norm_preserving (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ExistsAdaptedSetOfDeckGroup.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.existsAdaptedSetOfDeckGroup_of_fiberHomogeneity.{u} k iF iA p iP iC (fiber_homogeneity.{u} k p) (level_taylor_properties_terminal.{u} k p) (terminal_level_properties.{u} k p)
theorem group_of_deck_action (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ApproxSubringWithCurveOfDeckGroupExhaustion.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.PolynomialActionCriteria.approxSubringWithCurveOfDeckGroupExhaustion.{u} k iF iA p iP iC
theorem group_acts_affinely (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ApproxSubringIsAffinoid.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.approxSubringIsAffinoid_of_tateDivisionWithBounds.{u} k iF iA p iP iC (tate_division_with_bounds.{u} k p)
theorem actsOnGoodPoints (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ActsOnGoodPoints.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.actsOnGoodPoints_of_taylorMapUniquenessDisplacement.{u} k iF iA p iP iC (taylorMap_uniqueness_displacement.{u} k p)
theorem exists_residueTransitionMatrix (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.ExistsResidueTransitionMatrix.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.existsResidueTransitionMatrix_of_charP.{u} k iF iA p iP iC (exists_gauss_frame.{u} k p)
theorem exists_echelonBasis (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AnalyticFrames.ExistsEchelonBasis.{u} :=
  Desingularization.SemistableReduction.AnalyticFrames.existsEchelonBasis.{u}
theorem separableSpecialization (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AnalyticFrames.SeparableSpecialization.{u} p :=
  @Desingularization.SemistableReduction.AnalyticFrames.separableSpecialization.{u} p iP
theorem hasCanonical_of_isSepClosed (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AnalyticFrames.HasCanonicalOfIsSepClosed.{u} p :=
  @Desingularization.SemistableReduction.AnalyticFrames.hasCanonicalOfIsSepClosed_of_separableSpecialization.{u} p iP (separableSpecialization.{u} k p)
theorem hasCanonical_of_isPBasis (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AnalyticFrames.HasCanonicalOfIsPBasis.{u} p :=
  @Desingularization.SemistableReduction.AnalyticFrames.hasCanonicalOfIsPBasis_of_hasCanonicalOfIsSepClosed.{u} p iP (separableSpecialization.{u} k p) (hasCanonical_of_isSepClosed.{u} k p)
theorem triangularSubst_actsOnEchelonBasis (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AnalyticFrames.TriangularSubstActsOnEchelonBasis.{u} :=
  Desingularization.SemistableReduction.AnalyticFrames.weightEchelonBasis_triangular_action.{u}
theorem nonemptySetting_of_approxSubringWithCurve (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.NonemptySettingOfApproxSubringWithCurve.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.nonemptySetting_of_approxSubringIsAffinoid.{u} k iF iA p iP iC (group_acts_affinely.{u} k p) (actsOnGoodPoints.{u} k p) (exists_residueTransitionMatrix.{u} k p) (exists_echelonBasis.{u} k p) (hasCanonical_of_isPBasis.{u} k p) (triangularSubst_actsOnEchelonBasis.{u} k p) (isometry_extends.{u} k p)
theorem preArcExists_of_boundedDerivations (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.PreArcExistsOfBoundedDerivations.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.PolynomialActionCriteria.preArcExistsOfBoundedDerivations.{u} k iF iA p iP iC
theorem polyAct_of_preArcLargeResidue (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AlgClosedValuedFields.PolyActOfPreArcLargeResidue.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.PolynomialActionCriteria.polyActOfPreArcLargeResidue.{u} k iF iA p iP iC
theorem hasPolynomialFamily_of_approxSubring (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AnalyticFrames.HasPolynomialFamilyOfApproxSubring.{u} k iF p iP :=
  @Desingularization.SemistableReduction.AnalyticFrames.hasPolynomialFamilyOfApproxSubring_of_preArc.{u} k iF p iP (nonemptySetting_of_approxSubringWithCurve.{u} k p) (preArcExists_of_boundedDerivations.{u} k p) (polyAct_of_preArcLargeResidue.{u} k p)
theorem polyAct_of_infiniteDecks (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AffinoidFrames.PolyActOfInfiniteDecks.{u} k iF p :=
  @Desingularization.SemistableReduction.AnalyticFrames.polyActOfInfiniteDecks_of_deckGroup.{u} k iF p iP iC (exists_frameSetting_of_tangentSetting.{u} k p) (residue_points_countable_of_hull.{u} k p) (tensor_isometric.{u} k p) (residue_constant.{u} k p) (forall_frame_ball.{u} k p) (exists_deck_action.{u} k p) (deck_closed.{u} k p) (deck_action_free.{u} k p) (deck_norm_preserving.{u} k p) (group_of_deck_action.{u} k p) (hasPolynomialFamily_of_approxSubring.{u} k p)
theorem almostInvariantNearPerfectClosure (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.AlgClosedValuedFields.AlmostInvariantNearPerfectClosure.{u} k iF p :=
  @Desingularization.SemistableReduction.AlgClosedValuedFields.AlgClosedValuedFields.almostInvariantNearPerfectClosure_of_isometryExtends.{u} k iF iA p iP iC (isometry_extends.{u} k p)
theorem overconvergent_of_gaussPointFiber (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.ArtinSchreierDiscs.IsOverconvergentOfGaussPointLift.{u} k iF :=
  @Desingularization.SemistableReduction.ArtinSchreierDiscs.overconvergentOfGaussPointFiber_of_almostInvariant.{u} k iF iA p iP iC (almostInvariantNearPerfectClosure.{u} k p)
theorem exists_weightedGaussCompletion (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.ExistsWeightedGaussCompletion.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.existsWeightedGaussCompletion.{u} p iP
theorem exists_taylorMap (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.AdditivePolynomials.ExistsTaylorMap.{u} p :=
  @Desingularization.SemistableReduction.AdditivePolynomials.existsTaylorMap.{u} p iP

end Desingularization.SemistableReduction.AlgClosedValuedFields.FramesAndTaylorMaps
