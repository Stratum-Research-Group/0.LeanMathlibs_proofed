import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.LogResolution.UniformizationStates.GaussFieldExistence
import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralityConductor
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointsDetermined
import Desingularization.LogResolution.ContractionFlows.IntermediateFieldRelativePBasis
import Desingularization.LogResolution.IsometricExtensions.FiberFinitenessAndFlatDescent
import Desingularization.LogResolution.IsometricExtensions.PerfectGaussPointPBasis
import Desingularization.LogResolution.IsometricExtensions.UltrametricInverseFunction
import Desingularization.LogResolution.IsometricExtensions.GraphPointsFiniteSeparated
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
import Desingularization.LogResolution.IsometricExtensions.BigIsometricExtension
import Desingularization.LogResolution.IsometricExtensions.FiberFiniteOrTowerLevels
import Desingularization.LogResolution.IsometricExtensions.LimitLattice
import Desingularization.LogResolution.IsometricExtensions.UniversalIsometricExtension
import Desingularization.LogResolution.IsometricExtensions.VirtualCoordinatesFiberSystem
import Desingularization.LogResolution.OrthonormalFrames.BaseChangeOfNormOneRetraction
import Desingularization.LogResolution.OrthonormalFrames.BlockNormTranslationInvariance
import Desingularization.LogResolution.OrthonormalFrames.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.HomogeneousPolydisc
import Desingularization.LogResolution.OrthonormalFrames.BlockNormEqHullNorm
import Desingularization.LogResolution.OrthonormalFrames.BlockNormEqFlagHullNorm
import Desingularization.LogResolution.OrthonormalFrames.BlockNormIsometryInvariance
import Desingularization.LogResolution.OrthonormalFrames.FrameFixingTaylorPoint
import Desingularization.LogResolution.OrthonormalFrames.TaylorMapsCompatibility
import Desingularization.LogResolution.FFiniteResolution.GroundChange.TateSpanOfFlagBasis
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ConjugateHullPoint
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinatesByKind
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationConclusion
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrobeniusFiniteReduction
import Desingularization.LogResolution.FFiniteResolution.GroundChange.InfiniteFiberPartners
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ExtensionOfMargin
import Desingularization.LogResolution.FFiniteResolution.GroundChange.UniformWitnessGap
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FiniteFiberOfSeparated
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorRowIdentity
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ValuationTrivialOnConstants
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.FinitenessHypotheses

theorem smallExtensionEmbeds (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u} :=
  Desingularization.LogResolution.FiberSystems.smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed

theorem existsBigIsometricExtension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.ExistsBigIsometricExtension.{u} k :=
  @Desingularization.LogResolution.FiberSystems.existsBigIsometricExtension_of_smallExtensionEmbeds.{u} k iF (smallExtensionEmbeds k p hk)

theorem gaussFieldExists (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists.{u} k p :=
  @Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness.gaussFieldExists_of_perfectBaseField.{u} k iF iA p iP iC

theorem existsTowerFieldMap (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.ExistsTowerFieldMap.{u} k p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.existsTowerFieldMap k p

theorem towerProperties (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.TowerProperties.{u} p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.towerProperties p

theorem tangentSystemIsFiberSystem (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.VirtualCoordinatesIsFiberSystem.{u} k p :=
  Desingularization.LogResolution.FiberSystems.virtualCoordinatesIsFiberSystem (k := k) (p := p)

theorem fiberSystemBaseChangeAndVolume (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.FiberSystemBaseChangeAndVolume.{u} k p :=
  Desingularization.LogResolution.FiberSystems.fiberSystemBaseChangeAndVolume (k := k) (p := p)

theorem fiberSystemHomogeneous (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.FiberSystemHomogeneous.{u} k :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.fiberSystemHomogeneous k p

theorem intermediateFieldHasRelativePBasis (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis.{u} k p :=
  Desingularization.LogResolution.ArtinSchreierFlows.intermediateFieldHasRelativePBasis (k := k) (p := p)

theorem existsUniqueTaylorMap (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p :=
  @Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap.{u} p iP

theorem isometryExtends (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.IsometryExtends.{u} :=
  Desingularization.LogResolution.FiberSystems.isometryExtends.{u}

theorem existsNormOneRetraction (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.ExistsNormOneRetraction.{u} :=
  Desingularization.LogResolution.DeckTransformations.existsNormOneRetraction.{u}

theorem stateBaseChangeExists (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.StateBaseChangeExists.{u} k p :=
  @Desingularization.LogResolution.DeckTransformations.stateBaseChangeExists_of_existsNormOneRetraction.{u} k iF iA p iP iC (existsNormOneRetraction k p hk)

theorem ringHomUniqueAndDisplaced (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p :=
  @Desingularization.LogResolution.FiberSystems.ringHomUniqueAndDisplaced.{u} p iP

theorem restrictionIsometricRingHom (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.RestrictionIsometricRingHom.{u} k p :=
  @Desingularization.LogResolution.DeckTransformations.restrictionIsometricRingHom_of_existsUniqueTaylorMap.{u} k iF iA p iP iC (existsUniqueTaylorMap k p hk)

theorem tateSpanOfFlagBasis (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.TateSpanOfFlagBasis.{u} k p :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.tateSpanOfFlagBasis_of_charP k p

theorem taylorMapsCompatible_invariant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    @Desingularization.LogResolution.DeckTransformations.TaylorMapsCompatible.{u} k iF p Desingularization.LogResolution.DeckTransformations.QuotientKind.inv :=
  @Desingularization.LogResolution.DeckTransformations.taylorMapsCompatible_of_perfectBaseField.{u} k iF iA p iP iC Desingularization.LogResolution.DeckTransformations.QuotientKind.inv

theorem tangentIsHomogeneousPolydisc (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.TangentIsHomogeneousPolydisc.{u} k p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.tangentIsHomogeneousPolydisc k p

theorem isHomogeneousPolydisc_invariant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    @Desingularization.LogResolution.DeckTransformations.IsHomogeneousPolydisc.{u} k iF p Desingularization.LogResolution.DeckTransformations.QuotientKind.inv :=
  @Desingularization.LogResolution.DeckTransformations.isHomogeneousPolydisc_of_taylorMapsCompatible.{u} k iF iA p iP iC Desingularization.LogResolution.DeckTransformations.QuotientKind.inv (taylorMapsCompatible_invariant k p hk) (tangentIsHomogeneousPolydisc k p hk)
    (isometryExtends k p hk) (existsBigIsometricExtension k p hk)

theorem blockNormTranslationInvariant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.BlockNormTranslationInvariant.{u} k p :=
  @Desingularization.LogResolution.DeckTransformations.blockNormTranslationInvariant_of_relativePBasis.{u} k iF iA p iP iC (intermediateFieldHasRelativePBasis k p hk) (tangentSystemIsFiberSystem k p hk) (fiberSystemBaseChangeAndVolume k p hk) (fiberSystemHomogeneous k p hk)

theorem blockNormEqFlagHullNorm_invariant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    @Desingularization.LogResolution.DeckTransformations.BlockNormEqFlagHullNorm.{u} k iF p Desingularization.LogResolution.DeckTransformations.QuotientKind.inv :=
  @Desingularization.LogResolution.DeckTransformations.blockNormEqFlagHullNorm_of_taylorMapsCompatible.{u} k iF iA p iP iC Desingularization.LogResolution.DeckTransformations.QuotientKind.inv (taylorMapsCompatible_invariant k p hk)

theorem blockNormEqHullNorm_invariant (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    @Desingularization.LogResolution.DeckTransformations.BlockNormEqHullNorm.{u} k iF p Desingularization.LogResolution.DeckTransformations.QuotientKind.inv :=
  @Desingularization.LogResolution.DeckTransformations.blockNormEqHullNorm_of_blockNormEqFlagHullNorm.{u} k iF iA p iP iC Desingularization.LogResolution.DeckTransformations.QuotientKind.inv (blockNormEqFlagHullNorm_invariant k p hk) (restrictionIsometricRingHom k p hk)

theorem blockNormInvariantOfIsometry (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.BlockNormInvariantOfIsometry.{u} k p :=
  @Desingularization.LogResolution.DeckTransformations.blockNormInvariantOfIsometry_of_translationInvariant.{u} k iF iA p iP iC (blockNormTranslationInvariant k p hk)

theorem boundedPointIsConjugateHullPoint (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.BoundedPointIsConjugateHullPoint.{u} k p :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.boundedPointIsConjugateHullPoint_of_tateSpanOfFlagBasis k p (tateSpanOfFlagBasis k p hk)

theorem taylorPointsDetermined (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.TaylorPointsDetermined.{u} k p :=
  @Desingularization.LogResolution.DeckTransformations.taylorPointsDetermined_of_ringHomUniqueAndDisplaced.{u} k iF iA p iP iC (ringHomUniqueAndDisplaced k p hk)

theorem taylorPointFixingFrameIsOrigin (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.TaylorPointFixingFrameIsOrigin.{u} k p :=
  Desingularization.LogResolution.DeckTransformations.taylorPointFixingFrameIsOrigin_of_taylorMapsCompatible (k := k) (p := p) (taylorMapsCompatible_invariant k p hk) (blockNormTranslationInvariant k p hk) (blockNormEqHullNorm_invariant k p hk) (blockNormInvariantOfIsometry k p hk)
    (boundedPointIsConjugateHullPoint k p hk) (stateBaseChangeExists k p hk) (taylorPointsDetermined k p hk)

theorem firstBreakFiniteDeckGroup (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup.{u} k p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.firstBreakFiniteDeckGroup k p

theorem quotientIsTower (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.QuotientIsTower.{u} k p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.quotientIsTower k p

theorem quotientHomogeneous (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.QuotientHomogeneous.{u} k p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.quotientHomogeneous k p

theorem fibersUnderBaseChange (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.FibersUnderBaseChange.{u} k p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.fibersUnderBaseChange k p

theorem existsLimitLatticeOfBoundedDet (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.ExistsLimitLatticeOfBoundedDet.{u} :=
  Desingularization.LogResolution.FiberSystems.existsLimitLatticeOfBoundedDet.{u}

theorem linearlyCompact (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.LinearlyCompact.{u} :=
  Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness.linearlyCompact.{u}

theorem ultrametricInverseFunction (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u} :=
  Desingularization.LogResolution.FiberSystems.ultrametricInverseFunction.{u}

theorem fiberFiniteOrTowerLevels (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.FiberFiniteOrTowerLevels.{u} k p :=
  @Desingularization.LogResolution.FiberSystems.fiberFiniteOrTowerLevels_of_towerProperties.{u} k iF iA p iP iC (firstBreakFiniteDeckGroup k p hk) (quotientIsTower k p hk) (quotientHomogeneous k p hk)
    (fibersUnderBaseChange k p hk) (towerProperties k p hk) (existsTowerFieldMap k p hk) (existsLimitLatticeOfBoundedDet k p hk) (linearlyCompact k p hk) (ultrametricInverseFunction k p hk)

theorem graphPointsFiniteSeparated (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.GraphPointsFiniteSeparated.{u} k p :=
  Desingularization.LogResolution.FiberSystems.graphPointsFiniteSeparated (k := k) (p := p)

theorem almostOrthonormalPBasisOfTaylorBound (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.AlmostOrthonormalPBasisOfTaylorBound.{u} p :=
  @Desingularization.LogResolution.FiberSystems.almostOrthonormalPBasisOfTaylorBound.{u} p iP

theorem almostOrthonormalPBasisOverGaussPoint (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.AlmostOrthonormalPBasisOverGaussPoint.{u} k p :=
  @Desingularization.LogResolution.FiberSystems.almostOrthonormalPBasisOverGaussPoint_of_perfect.{u} k iF iA p iP iC (graphPointsFiniteSeparated k p hk) (almostOrthonormalPBasisOfTaylorBound k p hk) (existsUniqueTaylorMap k p hk) (ultrametricInverseFunction k p hk)

theorem clopenNbhdDiagonalFinite (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness.ClopenNbhdDiagonalFinite.{u} p :=
  Desingularization.LogResolution.FiberSystems.FlatDescentAndHulls.clopenNbhdDiagonalFinite k p

theorem finitePairsOfWound (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.FinitePairsOfWound.{u} k p :=
  Desingularization.LogResolution.DeckTransformations.FrameMatrixStability.of_perfectBaseField_of_taylorMapsCompatible (k := k) (p := p) (taylorMapsCompatible_invariant k p hk) (isHomogeneousPolydisc_invariant k p hk) (taylorPointFixingFrameIsOrigin k p hk) (gaussFieldExists k p hk)
    (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.separated_of_separatedAtOne (k := k) (p := p))
    (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.isFiniteFiberOfSeparated_of_infiniteFiberPartners (k := k) (p := p) (fiberFiniteOrTowerLevels k p hk) (graphPointsFiniteSeparated k p hk) (ultrametricInverseFunction k p hk)
      (ringHomUniqueAndDisplaced k p hk) (clopenNbhdDiagonalFinite k p hk)
      (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.existsUniformWitnessGap_of_almostOrthonormalPBasis (k := k) (p := p) (almostOrthonormalPBasisOverGaussPoint k p hk))
      (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.witnessSetIsClopenOfGapOfRigid (k := k) (p := p))
      (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.witnessIndependentOfRealization (k := k) (p := p)) (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.exists_extension_of_margin k p)
      (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.infiniteFiberPartners k p))
    (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.frobeniusFiniteReduction p) (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.preservesResidueOrthonormalityIntoComplete (p := p))
    (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.relationConclusionAtLevelsOfKind k p .inv)
    (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.existsSmallFrameCoordsAtLevelsOfKind p k .inv) (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.anchorDist_le_of_rowIdentity p) (towerProperties k p hk)
    (isometryExtends k p hk) (existsBigIsometricExtension k p hk)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.FinitenessHypotheses

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem finitePairsOfWound_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.FinitePairsOfWound.{u} (ULift.{u} (ZMod p)) p :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.FinitenessHypotheses.finitePairsOfWound (ULift.{u} (ZMod p)) p (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.valuationTrivialOnConstants_zmod p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
