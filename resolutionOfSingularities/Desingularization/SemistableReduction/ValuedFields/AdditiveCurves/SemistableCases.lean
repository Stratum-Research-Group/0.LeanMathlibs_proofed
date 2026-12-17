import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AbhyankarInequality
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparableLocalUniformization
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InitialDatum
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ClosedFibers
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TensorProductExtension
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.InitialSemistableModel
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ClosedLoci
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ModelConstruction
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Amalgamation
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HullCoordinateChange
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.LinearCompactness
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FlatTower
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MaximalImmediateExtension
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.TaylorPullback
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PullbackAmalgamation
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeriesFieldCompleteness
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FieldExtensionExistence
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberVolume
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.Thickening
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PthRootFibrationExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PurelyInseparableFibrationExtension
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SeparableIntermediateField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.LayerOverField
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UniversalValuedField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TowerTaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.LayerAutomorphism
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.StandardConjugation
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.FormalModel
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.StandardBaseChange
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TaylorShiftIsometry
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockCoeff
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.DeckTransformationOfPoints
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.LiftToFiniteExtension
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SurjectivityOnReduction
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TowerSubstitutionInverse
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.GroupActionOnSeries
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.GradedLayerBound
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HullAtIndex
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HullAtOrigin
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ValuationLayerInduction
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeparableTranscendenceBasis
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AlgebraicReduction
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.WeightFrameExistence
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TaylorExpansion
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SubstitutionInverse
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.RestrictedPowerSeriesReduction
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralDegreeBound
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.StabilizerAlgebraicClosure
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.PolynomialRootApproximation
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ReductionFinite
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IdempotentRelation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TateAlgebra
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.EtaleGenerator
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PIndependence
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.FrameExistence
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.DefiningRelation
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TaylorRootExistence
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ReductionData
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiniteFlatTower
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PartialDerivativeCriterion
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BlockDecomposition
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ChartBlockField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RestrictedHull
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.NearbyField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RootInClosedBall
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.TateAlgebraFiniteness
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.OrbitProductIntegral
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.MinimalTateAlgebra
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IntegralityCriterion
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AffinoidPoints
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeparablyGeneratedPerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FirstBreak
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DigitExpansion
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DenseFlatTower
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CyclicLayerOfPrime
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.LatticeUniformLimit
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.NewtonLemma
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TowerExistence
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.UniformBound
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiniteFiberConstants
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.WitnessInduction
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ClopenFiniteLocus
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiniteEndomorphismFiber
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.ClosedImage
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.DiscreteValuationRingFiniteness
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.InvariantDescent
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GaloisInvariants
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ClosedOrbits
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LocalHom
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockHom
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GradedPieceRoots
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AdaptedFrame
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckTransformationOfAlpha
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckTransformation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FormalCoordinateChange
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ContinuousSeriesEvaluation
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.StableTensorProduct
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.HasseDerivative
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckCardinality
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionBijectivity
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ActionExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckClass
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Freeness
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckNormalizer
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckTransformationCount
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RootExtension
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BoundedInverse
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.UnitCriterion
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PolynomialCoordinates
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Specialization
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.UpperTriangularCanonicalForm
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CanonicalForm
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.WeightRepresentation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftOfReduction
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ActionComposition
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ArcSmulInverse
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.BoundaryGrowth
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.WeightBound
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FrameInvariance
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.TensorProductBounded
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FrameInvariantDescent
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.UpperTriangularBasis
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.CharacteristicExpansion
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.PairInvariance
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.BasicTowerDescent
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.SemistableReductionDimThree
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.WoundOfTranscendence
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralBasis
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.LatticeFiniteGeneration
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BestApproximation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NewtonLift
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RingHomExistence
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.StrongSemistableReduction
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.OrthogonalBasis
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.CoordinateLineBlowup
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundCriterion
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.EndomorphismAlgebra
import Desingularization.SemistableReduction.ValuedFields.EndomorphismFiniteness.FiniteEndomorphism
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.DivisionEndomorphismRing
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.DerivationBlocks
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition

theorem gradedExistence_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GradedExistence.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.abhyankar_inequality.{u} k iF iA p iP iC
theorem taylorExpansion_coeff (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ExistsAdaptedBasis.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Slices.exists_open_ball.{u} k iF iA p iP iC
theorem clopenOfFinite_of_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TaylorExpansion.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Slices.taylor_expansion.{u} k iF iA p iP iC
theorem existsWindow_of_finite (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialDatum.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.initialDatum_of_existsAdaptedBasis.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_coeff.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_of_le.{u} k iF iA p iP iC)
theorem existsSemistableReduction_of_maximalImmediate (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.universalEmbedding.{u} :=
  Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.universal_embedding.{u}
theorem largeExtension_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.largeExtension.{u} k iF :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.exists_large_extension.{u} k iF p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsSemistableReduction_of_maximalImmediate.{u} k iF iA p iP iC)
theorem semistable_of_additive_reduction_charP (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.InitialDomain.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.initial_degree_bound.{u} k iF iA p (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.gradedExistence_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_of_finite.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.largeExtension_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem additive_curve_semistable_of_charP (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.maximalDenseEmbedding.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_semistableModel.{u} k iF p
theorem convexHullProperty_of_charP (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConvexHullProperty.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.isClosed_hull.{u} k iF iA p iP iC
theorem exists_isAlmostIterativeSubalgebra_of_isBroad (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.chartPolynomial.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SemistableModelExistence.exists_root_polynomial.{u} k iF iA p iP iC
theorem rootChart_comp (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.amalgamation.{u} :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.exists_amalgamation.{u}
theorem amalgamation_injective (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsHulls.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_coordinate_systems.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.convexHullProperty_of_charP.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_isAlmostIterativeSubalgebra_of_isBroad.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_comp.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.largeExtension_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem thickSubset_of_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.ExistsGlobalFrame.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.exists_generator.{u} k iF iA p iP iC
theorem invariantUnderInversion_mul (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.sigmaExtension.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.exists_section.{u} k iF iA p iP iC
theorem normalizedPreArcToAction_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.towerOfExtensions.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.isClosed_tower.{u} p iP
theorem isLinearlyCompact_taylorExpansion (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.MaximalImmediate.{u} :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.exists_maximalImmediateExtension.{u}
theorem clopenOfFinite_union (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.PullbackProperties.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.pullbackProperties_of_prime.{u} p iP
theorem clopenOfFinite_inter (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AmalgamationPullback.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.pullback_amalgamation.{u} p (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_union.{u} k iF iA p iP iC)
theorem clopenOfFinite_compl (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.seriesField.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.seriesField_isComplete.{u} p iP
theorem clopenOfFinite_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsCompatibleFields.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_field_extension.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.invariantUnderInversion_mul.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isLinearlyCompact_taylorExpansion.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_inter.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_compl.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_comp.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.largeExtension_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem hasPropertyOfFinite_mono (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.valuationCompatibleFiber.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.fiber_cycles_eq.{u} k iF p iP
theorem hasPropertyOfFinite_union (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.fiberVolume.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.fiber_volume_eq.{u} k iF p iP
theorem hasPropertyOfFinite_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.RootChart.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.exists_rootChart.{u} k iF iA p iP iC
theorem hasPropertyOfFinite_of_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.fiberHom.{u} k iF :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.fiber_homeomorph.{u} k iF iA p iP iC
theorem hasPropertyOfFinite_of_clopenOfFinite (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExistsFibrationExtensionAdjoinPthRoot.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.existsFibrationExtensionAdjoinPthRoot_of_rootChart.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_of_le.{u} k iF iA p iP iC)
theorem existsGlobalFrame_of_isLinearlyCompact (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExistsFibrationExtensionPurelyInseparable.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.existsFibrationExtensionPurelyInseparable_of_adjoin.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_of_clopenOfFinite.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_union.{u} k iF iA p iP iC)
theorem existsGlobalFrame_of_existsAdaptedBasis (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.SeparableIntermediate.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.intermediateField_isSeparable.{u} k iF iA p iP iC
theorem existsGlobalFrame_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsLayerOverField.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.existsLayerOverField.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_isLinearlyCompact.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_existsAdaptedBasis.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_of_finite.{u} k iF iA p iP iC)
theorem existsGlobalFrame_of_finite (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.taylorExpansion.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.exists_taylorExpansion.{u} p iP
theorem existsWindow_of_thickSubset (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.genericFiber.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.generic_fiber_eq.{u} k iF iA p iP iC
theorem existsWindow_mono (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.universalExtension.{u} :=
  Desingularization.SemistableReduction.RegularModels.HullDynamics.exists_universal_extension.{u}
theorem existsWindow_of_isLinearlyCompact (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.taylorTower.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.taylorExpansion_tower.{u} p iP
theorem taylorExpansion_sub (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.layerOfField.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_automorphism_of_field.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_finite.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_of_thickSubset.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_existsAdaptedBasis.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_isLinearlyCompact.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_of_isLinearlyCompact.{u} k iF iA p iP iC)
theorem taylorExpansion_neg (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsTowerLayer.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_automorphism_of_level.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_sub.{u} k iF iA p iP iC)
theorem taylorExpansion_sum (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.StandardFormConjecture.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_conjugate_standard.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_existsAdaptedBasis.{u} k iF iA p iP iC)
theorem taylorExpansion_prod (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsRetraction.{u} :=
  Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_retraction.{u}
theorem rootChart_pow (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.StandardBaseChange.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.isStandard_baseChange.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_prod.{u} k iF iA p iP iC)
theorem rootChart_mul (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerLayerConjecture.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_conjugate_automorphism.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC)
theorem amalgamation_unique (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.taylorIso.{u} :=
  Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.taylorShift_isometry.{u}
theorem maximalImmediate_amalgamation (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.blockCoeff.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.blockCoeff_eq.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_unique.{u} k iF iA p iP iC)
theorem existsSemistableReduction_of_rootChart (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.deckPoints.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.deckTransformation_of_points.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_map.{u} k iF iA p iP iC)
theorem isLinearlyCompact_of_amalgamation (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.towerLayerAt.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_lift_to_finite_extension.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_sum.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_pow.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_mul.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_amalgamation.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsSemistableReduction_of_rootChart.{u} k iF iA p iP iC)
theorem clopenOfFinite_empty (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.surjectiveLayer.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.surjective_on_reduction.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_map.{u} k iF iA p iP iC)
theorem hasPropertyOfFinite_empty (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.towerInvariant.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.substitution_bijective.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_map.{u} k iF iA p iP iC)
theorem existsWindow_of_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.actionLayer.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_group_action_on_series.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_empty.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_pow.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_sum.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_union.{u} k iF iA p iP iC)
theorem existsGlobalFrame_of_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.gradedLayer.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.graded_layer_bound.{u} k iF iA p iP iC
theorem existsAdaptedBasis_of_amalgamation (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsIdealHull.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_at_index.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_mul.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_isAlmostIterativeSubalgebra_of_isBroad.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_unique.{u} k iF iA p iP iC)
theorem semistableModel_exists (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsBaseHull.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_at_zero.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_of_finite.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_existsAdaptedBasis.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_mul.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_isAlmostIterativeSubalgebra_of_isBroad.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_of_le.{u} k iF iA p iP iC)
theorem isSemistable_of_isSmooth_genericFiber (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.layerInduction.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.valuation_layer_induction.{u} k iF iA p iP iC
theorem isRegular_of_isSemistable (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsDenseEmbedding.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_separableTranscendenceBasis.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_injective.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_neg.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isLinearlyCompact_of_amalgamation.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_empty.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsAdaptedBasis_of_amalgamation.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.semistableModel_exists.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isSemistable_of_isSmooth_genericFiber.{u} k iF iA p iP iC)
theorem unitSubgroup_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.unitSubgroup.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.unitSeries_eq.{u} p iP
theorem existsOrthogonalBasis_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsOrthogonalBasis.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_orthonormalBasis.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_finite.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.unitSubgroup_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem existsWeightFrame_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsWeightFrame.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.existsWeightFrame.{u} k iF iA p iP iC
theorem existsFlatModel_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsFlatModel.{u} :=
  Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_formalModel.{u}
theorem taylorFactorization_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorFactorization.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.taylor_factorization.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_finite.{u} k iF iA p iP iC)
theorem valuationInvariant_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ValuationInvariant.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_subst_inverse.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorFactorization_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem residueFieldProperties_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ResidueFieldProperties.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.residueField_extension_finite.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_finite.{u} k iF iA p iP iC)
theorem finiteExtensionBound_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FiniteExtensionBound.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.restrictedPowerSeries_reduction.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsFlatModel_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.valuationInvariant_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.residueFieldProperties_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.largeExtension_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem exists_semistable_model_of_charP (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ambientAlgebraicClosure.{u} :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.exists_isAlgClosed_ambient_field.{u}
theorem coeff_mem_of_isAlmostIterativeSubalgebra (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.integralDegree.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.degree_bound_of_isIntegral.{u} p iP
theorem tendsto_coeff_of_isAlmostIterativeSubalgebra (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.stabilizer.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.stabilizer_of_ambientAlgebraicClosure.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_semistable_model_of_charP.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.coeff_mem_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC)
theorem inv_mem_of_initialIndex_eq_zero (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.cubicPolynomial.{u} :=
  Desingularization.SemistableReduction.RegularModels.HullDynamics.polynomial_root_approximation.{u}
theorem coeff_zero_eq_self (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffineSemistableReduction.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.affinoid_reduction_finite.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_finite.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.tendsto_coeff_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.inv_mem_of_initialIndex_eq_zero.{u} k iF iA p iP iC)
theorem coeff_comp_sub_choose_mul_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.IdempotentLifting.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.idempotentRelation.{u} p iP
theorem integralDegree_le_of_isAlmostIterativeSubalgebra (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.tateAlgebra.{u} :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.tateAlgebra_spec.{u}
theorem etaleGenerator_of_infinitePerfectField_charP (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.etaleGenerator.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_etale_generator.{u} p iP
theorem polynomialIndependent_of_infinitePerfectField_charP (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.PolynomialIndependent.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.pIndependent_exists.{u} p iP
theorem existsFrame_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExistsFrame.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_frame.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWeightFrame_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.coeff_comp_sub_choose_mul_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.integralDegree_le_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.etaleGenerator_of_infinitePerfectField_charP.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.polynomialIndependent_of_infinitePerfectField_charP.{u} k iF iA p iP iC)
theorem semistable_reduction_additive_charP (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ChartAlgebra.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.generators_isAlgebraic.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsOrthogonalBasis_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWeightFrame_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.finiteExtensionBound_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.coeff_zero_eq_self.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsFrame_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.residueFieldProperties_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem definingRelation_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.definingRelation.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_defining_relation.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.residueFieldProperties_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem stabilizer_mem_of_isAlmostIterativeSubalgebra (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.chartTargetRing.{u} k iF p Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind.inv :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_root_of_taylor_bound.{u} k iF iA p iP iC Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind.inv
theorem exists_ne_zero_initialIndex_ne_zero (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.standardPropertyDatum.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.stable_locus_dense.{u} k iF iA p iP iC
theorem initialIndex_mul (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.chartPropertyDatum.{u} k iF p Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind.inv :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.partialDerivative_criterion.{u} k iF iA p iP iC Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind.inv (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.stabilizer_mem_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_ne_zero_initialIndex_ne_zero.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.largeExtension_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem initialIndex_add_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.IsBlockConjugate.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_blockDecomposition.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_existsAdaptedBasis.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_of_le.{u} k iF iA p iP iC)
theorem coeff_mul_eq_sum (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.blockField.{u} k iF p Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind.inv :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.blockField_of_chartTargetRing.{u} k iF iA p iP iC Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind.inv (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.stabilizer_mem_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC)
theorem blockHull_inv_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockHull.{u} k iF p Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind.inv :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.restrictedHull_exists.{u} k iF iA p iP iC Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind.inv (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.coeff_mul_eq_sum.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.residueFieldProperties_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem nuInvariant_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.nuInvariant.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.nuInvariant_of_isBlockConjugate.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.initialIndex_add_le.{u} k iF iA p iP iC)
theorem fieldGenerator_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.fieldGenerator.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_linearized_polynomial.{u} k iF iA p iP iC
theorem isTateFinite_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.IsTateFinite.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.tateAlgebra_finiteness.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWeightFrame_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsOrthogonalBasis_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.finiteExtensionBound_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.coeff_zero_eq_self.{u} k iF iA p iP iC)
theorem muOrbit_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.muOrbit.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.orbitProd_isIntegral.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC)
theorem valuation_coeff_mul_pow_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateGenerators.{u} :=
  Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.tateAlgebra_isMinimal.{u} (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.inv_mem_of_initialIndex_eq_zero.{u} k iF iA p iP iC)
theorem derivationData_of_isAlmostIterativeSubalgebra (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RootsOfUnityIntegral.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.integrality_criterion.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_prod.{u} k iF iA p iP iC)
theorem divisibilityData_of_derivationData (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ambientAlgebraPoint.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_point_affinoid.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isTateFinite_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.muOrbit_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.valuation_coeff_mul_pow_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.derivationData_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.clopenOfFinite_compl.{u} k iF iA p iP iC)
theorem tateAlgebra_map_of_isAlmostIterativeSubalgebra (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BallContainment.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.exists_root_in_closedBall.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.fieldGenerator_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.divisibilityData_of_derivationData.{u} k iF iA p iP iC)
theorem actionOver_of_isBroad (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TaylorExpansionAtPoint.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.taylor_expansion_at_point.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.unitSubgroup_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem separableSubfield_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.separableSubfield.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.isSeparablyGenerated_of_perfectField.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.stabilizer_mem_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.initialIndex_add_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.blockHull_inv_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.nuInvariant_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.tateAlgebra_map_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.actionOver_of_isBroad.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_pow.{u} k iF iA p iP iC)
theorem finiteZeros_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.FiniteZeros.{u} :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.finiteZeros.{u} k iF iA p iP iC
theorem firstBreak_of_infinitePerfectField_charP (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.firstBreak.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.firstBreak_of_prime.{u} p iP
theorem existsReduction_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.ExistsReduction.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.exists_digit_expansion.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.finiteZeros_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.firstBreak_of_infinitePerfectField_charP.{u} k iF iA p iP iC)
theorem breaksDeckGroup_of_infinitePerfectField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.BreaksDeckGroup.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.exists_breaksDeckGroup.{u} k iF iA p iP iC
theorem existsAlmostIterativeSubalgebra_of_actionOver (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.cyclicLayer.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.cyclicLayer_of_prime.{u} p iP
theorem taylorExpansion_add (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.quotientTower.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.quotient_tower.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsAlmostIterativeSubalgebra_of_actionOver.{u} k iF iA p iP iC)
theorem taylorExpansion_mul (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.quotientPropertyDatum.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.quotient_locus.{u} k iF iA p iP iC
theorem taylorExpansion_zero (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.fiberExtension.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.fiber_extension.{u} k iF iA p iP iC
theorem taylorExpansion_one (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.LatticeInfimum.{u} :=
  Desingularization.SemistableReduction.RegularModels.HullDynamics.latticeLimit_exists.{u}
theorem taylorExpansion_smul (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLinearlyCompact.{u} :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.isLinearlyCompact.{u}
theorem taylorExpansion_pow (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonPolygon.{u} :=
  Desingularization.SemistableReduction.RegularModels.HullDynamics.newton_lemma.{u}
theorem taylorExpansion_comp (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerOutput.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.tower_spec.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.breaksDeckGroup_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_add.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_mul.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_zero.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.invariantUnderInversion_mul.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_one.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_smul.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_pow.{u} k iF iA p iP iC)
theorem taylorExpansion_injective (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.PointProperties.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.isClosed_point.{u} k iF iA p iP iC
theorem taylorExpansion_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.pullbackBound.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.pullback_bound.{u} p iP
theorem rootChart_injective (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.DegreeBound.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.exists_bound.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_injective.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_finite.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_pow.{u} k iF iA p iP iC)
theorem rootChart_surjective (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.Finiteness.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.finite_fiber.{u} k iF p (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_injective.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_injective.{u} k iF iA p iP iC)
theorem rootChart_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.FiniteClopen.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.finite_of_isClopen.{u} k iF iA p iP iC
theorem rootChart_comap (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.HullDynamics.witnessInduction.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.witnessInduction_of_pointProperties_of_amalgamation.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_injective.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_comp.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.exists_semistable_model_of_charP.{u} k iF iA p iP iC)
theorem rootChart_valuation_eq (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.ClopenOfFinite.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.isClopen_finite_locus.{u} k iF iA p iP iC
theorem rootChart_isFlatChart (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.HasPropertyOfFinite.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.finite_endomorphism_fiber.{u} k iF p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_comp.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_surjective.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_comap.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_injective.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_valuation_eq.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_pow.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.unitSubgroup_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem rootChart_isInvertibleChart (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.ExistsWindow.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.isClosed_range.{u} p iP
theorem amalgamation_comm (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FiniteDomain.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.dvr_finiteness.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.definingRelation_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.stabilizer_mem_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.initialIndex_mul.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.separableSubfield_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsReduction_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_isFlatChart.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.rootChart_isInvertibleChart.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.largeExtension_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem amalgamation_assoc (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.invariantBaseChange.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.invariant_baseChange.{u} p iP
theorem amalgamation_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.IsInvertibleChart.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.invariants_descend.{u} k iF p iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_add.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_assoc.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_map.{u} k iF iA p iP iC)
theorem amalgamation_valuation_eq (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.IsFlatChart.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.HullDynamics.ClosedFiniteLocus.flat_of_isClosed_of_dense.{u} k iF iA p iP iC
theorem amalgamation_residueField (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ConstantExtension.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.reduction_constants_separable.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_finite.{u} k iF iA p iP iC)
theorem amalgamation_isLocalRing (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ValueGroupCondition.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction.exists_gamma.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_residueField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.tateAlgebra_map_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC)
theorem amalgamation_flat (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.tangentComparison.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction.tangent_comparison.{u} k iF iA p iP iC
theorem thickSubset_mono (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ThickSubset.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.exists_thickeningSubst.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.taylorExpansion_coeff.{u} k iF iA p iP iC)
theorem thickSubset_inter (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.pointHom.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_local_hom.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_flat.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_of_finite.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_mono.{u} k iF iA p iP iC)
theorem thickSubset_union (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.blockHom.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.blockHom_of_valuationCompatibleFiber_of_fiberHom.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.hasPropertyOfFinite_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_flat.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_inter.{u} k iF iA p iP iC)
theorem thickSubset_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u} :=
  Desingularization.SemistableReduction.RegularModels.GeometricFields.exists_root_of_nested.{u}
theorem thickSubset_comap (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExistsAnalyticFrame.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_adapted_frame.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_map.{u} k iF iA p iP iC)
theorem thickSubset_nonempty (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExistsDeckTransformation.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction.exists_deckTransformation.{u} k iF iA p iP iC
theorem thickSubset_univ (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.DeckTransformationsExist.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_deckTransformation.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_comap.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_nonempty.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.finiteZeros_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem maximalImmediate_exists (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ofLiftedReductionData.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_formal_coordinate_change.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_finite.{u} k iF iA p iP iC)
theorem maximalImmediate_unique (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.countSet.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.continuous_series_eval.{u} k iF p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.unitSubgroup_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_map.{u} k iF iA p iP iC)
theorem maximalImmediate_valuation_eq (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorProductStable.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.tensorProductStable.{u} k iF iA p iP iC
theorem maximalImmediate_residueField_eq (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckExtension.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_bounded_extension.{u} k iF p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.unitSubgroup_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_finite.{u} k iF iA p iP iC)
theorem maximalImmediate_of_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.chartDatumTaylorExpansion.{u} k iF p Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind.top :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.expansion_exists.{u} k iF iA p iP iC Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExtensionKind.top
theorem maximalImmediate_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.deckCardinality.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.deckCardinality_of_deckExtension.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_residueField_eq.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_inter.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_flat.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.unitSubgroup_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.largeExtension_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem maximalImmediate_isLinearlyCompact (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.MaximalExtensionProperties.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.substitution_bijective_of_injective.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_map.{u} k iF iA p iP iC)
theorem maximalImmediate_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExistsDeckAction.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_extension_of_action.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_residueField_eq.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.unitSubgroup_of_infinitePerfectField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsGlobalFrame_of_finite.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_isLinearlyCompact.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_union.{u} k iF iA p iP iC)
theorem invariantUnderInversion_inv (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckClass.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.deckClass_of_pointHom.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_inter.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_isLinearlyCompact.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_map.{u} k iF iA p iP iC)
theorem invariantUnderInversion_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.IsFreeDeckAction.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.moduleFree.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_isLinearlyCompact.{u} k iF iA p iP iC)
theorem invariantUnderInversion_of_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckNormalizer.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.deckNormalizer_of_blockHom.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_union.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_isLinearlyCompact.{u} k iF iA p iP iC)
theorem invariantUnderInversion_comp (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.curveActionDataOfGroupAction.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction.curveActionData_of_groupAction.{u} k iF iA p iP iC
theorem invariantUnderInversion_one (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.IsAffineCurveData.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_root_extension_of_isComplete.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.integralDegree_le_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC)
theorem existsAdaptedBasis_of_isLinearlyCompact (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.unitAction.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_hasBoundedCoeffs_inverse.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.unitSubgroup_of_infinitePerfectField.{u} k iF iA p iP iC)
theorem existsAdaptedBasis_of_finite (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.transitionMap.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.isUnit_of_residue_ne_zero.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.thickSubset_of_le.{u} k iF iA p iP iC)
theorem existsAdaptedBasis_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExistsCoordinateFrame.{u} :=
  Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_polynomial_coordinates.{u}
theorem existsAdaptedBasis_of_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.Spectrum.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_specialization.{u} p iP
theorem existsAdaptedBasis_of_maximalImmediate (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CanonicalChart.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_canonical_form_upperTriangular.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsAdaptedBasis_of_le.{u} k iF iA p iP iC)
theorem normalizedPreArcToAction_injective (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CanonicalForm.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_canonical_form.{u} p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsAdaptedBasis_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsAdaptedBasis_of_maximalImmediate.{u} k iF iA p iP iC)
theorem normalizedPreArcToAction_comp (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CoordinateRepresentation.{u} :=
  Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_representation.{u}
theorem normalizedPreArcToAction_apply (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.orthogonalBasisDataOfCurveAction.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.exists_lift_of_reduction.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.invariantUnderInversion_one.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsAdaptedBasis_of_isLinearlyCompact.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsAdaptedBasis_of_finite.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsAdaptedBasis_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_injective.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_comp.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC)
theorem normalizedPreArcToAction_valuation_eq (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExistsSemistableReduction.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction.finite_invariants.{u} k iF iA p iP iC
theorem normalizedPreArcToAction_of_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NormalizedPreArcToAction.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationAction.isPretransitive_of_preimage.{u} k iF iA p iP iC
theorem isLinearlyCompact_of_finite (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.groupAction.{u} k iF p iP :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.groupAction_spec.{u} k iF p iP (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_apply.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_valuation_eq.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.normalizedPreArcToAction_of_le.{u} k iF iA p iP iC)
theorem isLinearlyCompact_of_le (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ExponentCondition.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AnalyticFrame.alpha_spec.{u} k iF p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_exists.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_unique.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_valuation_eq.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.amalgamation_residueField.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.tateAlgebra_map_of_isAlmostIterativeSubalgebra.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.maximalImmediate_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.invariantUnderInversion_inv.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.invariantUnderInversion_map.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.invariantUnderInversion_of_le.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.invariantUnderInversion_comp.{u} k iF iA p iP iC) (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isLinearlyCompact_of_finite.{u} k iF iA p iP iC)
theorem isLinearlyCompact_map (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InvariantUnderInversion.{u} k iF p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Slices.inv_mem_of.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.existsWindow_mono.{u} k iF iA p iP iC)
theorem isLinearlyCompact_of_maximalImmediate (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.BoundaryGrowthBound.{u} k iF :=
  @Desingularization.SemistableReduction.RegularModels.UniversalSplitting.boundaryGrowthBound_of_invariantUnderInversion.{u} k iF iA p iP iC (@Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition.isLinearlyCompact_map.{u} k iF iA p iP iC)
theorem isLinearlyCompact_inter (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.differentialMultiplicity.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.exists_weight_bound.{u} p iP
theorem isLinearlyCompact_sup (k : Type u) [iF : Field k] [iA : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] :
    Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.taylorPullback.{u} p :=
  @Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.taylorPullback_of_prime.{u} p iP

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CaseDecomposition
