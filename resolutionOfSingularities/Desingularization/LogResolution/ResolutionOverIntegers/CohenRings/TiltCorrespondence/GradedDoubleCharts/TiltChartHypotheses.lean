import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TiltWithProductStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DoubleChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.RelativeFrobeniusPBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedTiltOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.UnitOrPrimeCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ClosedBallOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.JouanolouTrick
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorOfNatCastNeZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedPresentationFreeConormal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.SymmetricAlgebraIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.AdaptedProductChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ProductDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TowerRetractOfCommonPrincipalOpens
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.LocalTrivialityOfHomogeneousOpens
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.LocallyTrivialGradedFibration
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PullbackMonomialIdealPower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PrimeBoundaryComponentsCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.BoundaryDivisorData
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LaurentChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.TorusTorsorAffine
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.TorusCoordinatePrimes
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.CommonHomogeneousPrincipalOpens
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.PrincipalOpensBasisOfFiniteGeneration
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure TiltChartHypotheses (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop where
  existsStrictChart : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartOfNatCastNeZero Λ
  poly : GradedZariskiChartOverMixedLaurentExtension (p := p) Λ

theorem zariskiChartOverMixedLaurentExtension_of_graded (Λ : Type u) [CommRing Λ] (h : GradedZariskiChartOverMixedLaurentExtension (p := p) Λ) : ZariskiChartOverMixedLaurentExtension (p := p) Λ := by
  intro K K' _ _ _ _ _ _ j F F' zc a l e₁ e₂ z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨zc', hA, hI, 𝒢, σ, Φ, g1, g2, -, hco, ht, hι, hx, hα, -⟩ :=
    h K K' j F F' zc a l e₁ e₂ z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨zc', ⟨hI, 𝒢, g1, g2⟩, hA, σ, Φ, ht, fun l l' e _ => by rw [hco, e]; rfl,
    fun l k e => ⟨zc'.xA l, (hco l).trans (by rw [e]; rfl), zc'.hx l⟩, hι, hx, hα⟩

theorem existsTiltWithProductStructure_of_tiltChartHypotheses (V : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u}
    [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hAC : MonicPolynomialsHaveRoots V) (H : TiltChartHypotheses Λ hB) : ExistsTiltWithProductStructure V Λ hB :=
  have hFN := ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hLocTrivial := LocalTrivialityFromPrincipalOpens.locallyTrivial_of_hasCommonHomogeneousPrincipalOpens Λ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.hasCommonHomogeneousPrincipalOpens Λ)
  existsTiltWithProductStructure_of_finiteNormalization V Λ hB hFN hAC (noetherianAffineReplacement_of_isNoetherianRing Λ)
    (existsTorusTorsorWithLogCharts_of_natCastNeZero Λ hB (chartAxioms_of_frobeniusLiftBase hB) (varietyProperties_of_frobeniusLiftBase hB) (gradingProperties_of_frobeniusLiftBase hB) (BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsBoundaryDivisorData Λ)
      (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.laurentChartProperties Λ) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine.torusTorsorIsAffine_of_laurentChartProperties Λ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.laurentChartProperties Λ))
      (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.torusCoordsSpanDistinctPrimes Λ) (TorsorProductForm.torsorProductFormOverChart_of_coordIsUnitOrPrime Λ hB (MixedChartAdditivity.TiltIdealTransfer.PrimeCoordinateClosedBall.coordIsUnitOrPrime Λ) H.poly) H.existsStrictChart)
    (existsGradedPresentationFreeConormal_of_indepModSq Λ hB symmetricAlgebraFamilyIndepModSq) (existsGradedTiltOfChart Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.hasHomogeneousPrincipalNeighbourhoods Λ) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.hasHomogeneousPrincipalNeighbourhoods κ)
    (existsGradedDoubleChart_of_base_of_localization Λ hB (existsBaseDoubleChartFromZariskiChart Λ hB) (existsGradedLocalizationOfDoubleChart Λ hB)) H.existsStrictChart (ProductDoubleChart.productDoubleChartOfProductZariskiChart Λ κ)
    (existsAdaptedProductChart_of_locallyTrivial Λ t hLocTrivial (zariskiChartOverMixedLaurentExtension_of_graded Λ H.poly)) (LocallyTrivialGradedFibration.isLocallyProductWithGenericFibers_of_locallyTrivialOverEveryChart Λ t hLocTrivial)
    (towerRetractOverNonHomogeneous_of_hasCommonPrincipalOpens Λ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.hasCommonHomogeneousPrincipalOpens Λ) t) (PullbackMonomialIdeal.pullbackMonomialIdealIsPower Λ t) (boundaryComponentsPrime Λ hB)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
