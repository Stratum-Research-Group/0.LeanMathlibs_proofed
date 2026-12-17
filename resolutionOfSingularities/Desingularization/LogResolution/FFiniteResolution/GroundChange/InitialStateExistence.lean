import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
import Desingularization.LogResolution.UniformizationStates.AlgClosedValuedFieldReduction
import Desingularization.LogResolution.UniformizationStates.VirtualCoordinatePolydisc
import Desingularization.LogResolution.IsometricExtensions.BigIsometricExtension
import Desingularization.LogResolution.IsometricExtensions.UniversalIsometricExtension
import Desingularization.LogResolution.OrthonormalFrames.NormalFormEverywhere
import Desingularization.LogResolution.FFiniteResolution.GroundChange.ValuationTrivialOnConstants
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.InitialStateHypotheses

theorem existsOrthoPBasisOfThick (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.AlgClosedValuedFields.ExistsOrthoPBasisOfThick.{u} k p :=
  @Desingularization.LogResolution.AlgClosedValuedFields.AlgClosedValuedFields.existsOrthoPBasisOfThick.{u} k iF iA p iP iC

theorem taylorMapBound (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.AlgClosedValuedFields.TaylorMapBound.{u} k p :=
  @Desingularization.LogResolution.AlgClosedValuedFields.AlgClosedValuedFields.taylorMapBound.{u} k iF iA p iP iC

theorem existsVirtualCoordinatesPolydisc (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.AlgClosedValuedFields.ExistsVirtualCoordinatesPolydisc.{u} k p :=
  @Desingularization.LogResolution.AlgClosedValuedFields.existsVirtualCoordinatesPolydisc.{u} k iF iA p iP iC
    (@Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.InitialStateHypotheses.existsOrthoPBasisOfThick.{u} k iF iA p iP iC hk)
    (@Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.InitialStateHypotheses.taylorMapBound.{u} k iF iA p iP iC hk)

theorem smallExtensionEmbeds (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u} :=
  Desingularization.LogResolution.FiberSystems.smallExtensionEmbeds_of_existsIsometricCompleteAlgClosed Desingularization.LogResolution.AlgClosedValuedFields.existsIsometricCompleteAlgClosed

theorem existsBigIsometricExtension (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.FiberSystems.ExistsBigIsometricExtension.{u} k :=
  @Desingularization.LogResolution.FiberSystems.existsBigIsometricExtension_of_smallExtensionEmbeds.{u} k iF (@Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.InitialStateHypotheses.smallExtensionEmbeds.{u} k iF iA p iP iC hk)

theorem existsInitialState (k : Type u) [iF : Field k] [iA : Desingularization.PerfectBaseField k] (p : ℕ) [iP : Fact p.Prime] [iC : CharP k p] (hk : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.ValuationTrivialOnConstants.{u} k) :
    Desingularization.LogResolution.DeckTransformations.ExistsInitialState.{u} k p :=
  @Desingularization.LogResolution.DeckTransformations.ValuationPBasis.existsInitialState_of_existsVirtualCoordinatesPolydisc.{u} k iF p iP iC
    (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.InitialStateHypotheses.existsVirtualCoordinatesPolydisc k p hk)
    (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.InitialStateHypotheses.existsBigIsometricExtension k p hk)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.InitialStateHypotheses

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances

theorem existsInitialState_zmod (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.DeckTransformations.ExistsInitialState.{u} (ULift.{u} (ZMod p)) p :=
  Desingularization.LogResolution.FFiniteRings.GroundFieldChange.InductionHypotheses.InitialStateHypotheses.existsInitialState (ULift.{u} (ZMod p)) p (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances.valuationTrivialOnConstants_zmod p)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.PrimeFieldInstances
