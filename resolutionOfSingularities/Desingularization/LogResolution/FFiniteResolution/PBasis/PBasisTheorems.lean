import Desingularization.LogResolution.FFiniteResolution.PBasis.InjectivityOfPIndependentImage
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.UnitTransitionMatrix
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalizationOfPBasisSubalgebra
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationMemPow
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterion
import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
import Desingularization.LogResolution.FFiniteResolution.PBasis.ValuationCloseRingHom
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisConductor
namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties

universe u

variable (p : ℕ) [Fact p.Prime]

theorem injectiveOfPIndependentImage : InjectiveOfPIndependentImage.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.injectiveOfPIndependentImage (p := p)

theorem existsFGPBasisSubalgebraBetween : ExistsFGPBasisSubalgebraBetween.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsFGPBasisSubalgebraBetween (p := p)

theorem isPBasisOfUnitTransitionMatrix : IsPBasisOfUnitTransitionMatrix.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPBasisOfUnitTransitionMatrix (p := p)

theorem regularLocalizationOfPBasisSubalgebra : RegularLocalizationOfPBasisSubalgebra.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.regularLocalizationOfPBasisSubalgebra (p := p)

theorem isPBasisRegularParamsAppendResidueLift : IsPBasisRegularParamsAppendResidueLift.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasisRegularParamsAppendResidueLift (p := p)

theorem isPBasisFractionRing : IsPBasisFractionRing.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasisFractionRing (p := p)

theorem smallValuationMemPowOfRegularModel : SmallValuationMemPowOfRegularModel.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.smallValuationMemPowOfRegularModel (p := p)

theorem hasUniquePDegreeOfFrobeniusFinite : HasUniquePDegreeOfFrobeniusFinite.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p)

theorem frobeniusFiniteOfHasPDegree : FrobeniusFiniteOfHasPDegree.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree (p := p)

theorem pBasisLiftUniqueOfNilpotent : PBasisLiftUniqueOfNilpotent.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pBasisLiftUniqueOfNilpotent (p := p)

theorem pBasisLiftUniqueOfAdicComplete : PBasisLiftUniqueOfAdicComplete.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pBasisLiftUniqueOfAdicComplete (p := p)

theorem existsUniqueTaylorMap : ExistsUniqueTaylorMap.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap (p := p)

theorem ringHomEqOfValuationClosePBasis : RingHomEqOfValuationClosePBasis.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.ringHomEqOfValuationClosePBasis (p := p)

theorem pDegreeAddTrdeg : PDegreeAddTrdeg.{u} p := Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg (p := p)

theorem kaehlerBasisOfPBasis : KaehlerBasisOfPBasis.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.kaehlerBasisOfPBasis (p := p)

theorem regularIffKaehlerLocallyGenerated : RegularIffKaehlerLocallyGenerated.{u} p := PBasisComponents.regularIffKaehlerLocallyGenerated_of_pDegreeAddTrdeg (p := p) (pDegreeAddTrdeg p)

theorem existsLiftModPowOfPIndepConductor : ExistsLiftModPowOfPIndepConductor.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor.existsLiftModPowOfPIndepConductor (p := p)

theorem ringHomEqOfValuationCloseConductor : RingHomEqOfValuationCloseConductor.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor.ringHomEqOfValuationCloseConductor (p := p)

theorem existsConductorPBasisLocalization : ExistsConductorPBasisLocalization.{u} p := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.LiftModPowConductor.existsConductorPBasisLocalization (p := p)

theorem pBasisNormedUniqueness : PBasisNormedUniqueness.{u} p := ⟨ringHomEqOfValuationCloseConductor p, ringHomEqOfValuationClosePBasis p⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties
