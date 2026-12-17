import Desingularization.CubePatching.CollarCutoff
import Desingularization.CubePatching.SeenByAllFunctions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback.CenterOfDominatingRing
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.CotangentIndependence
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartRankFormula
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartAtSncPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupTowerGerm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.JacobianNormUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereGermDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.RegularParametersLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IntegralClosureIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.SemistableReduction.Patching.SeeingModelInputs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianUnits.JacobianDeterminant
section
open MvPowerSeries
universe u w w'

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianUnits.jacobianDet_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C')
    (j' : S' →+* WittVector p O) (τ' : Fin n → O) (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ') (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J')
    (hE : ∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E = j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L).det := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isDomain_of_perfectCompleteValuation V
  have hc : ∀ i l, coeff (Finsupp.single l 1) (E i) = j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition C C' L i l) := by
    intro i l
    have h := congrArg (coeff (Finsupp.single l 1)) (hE i)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.coeff_single_one_eq_logCoordOrOne_mul_partialDeriv C' j' J' hJ.1 hJ.2 l] at h
    rw [← MvPowerSeries.c_eq_algebraMap, map_add, coeff_C, coeff_C_mul] at h
    simp only [Finsupp.single_eq_zero, one_ne_zero, if_false, zero_add] at h
    by_cases hi : i ∈ C.xs
    · have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.nu_mul_partialDeriv_map_coord C C' L i hi l, map_mul] at h
      exact (mul_left_cancel₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.lift_map_coord_ne_zero V C C' L j' τ' hL i hi) h).symm
    · have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, map_one, map_one, one_mul] at h
      rw [← h]
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.logJacobianTransition, hi]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet
  rw [RingHom.map_det]
  congr 1
  ext i l
  simp [hc]
end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.JacobianUnits.JacobianDeterminant
