import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerLift.LiftUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.CentredChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ClosedCover
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.GenericTiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UncountablePerfectValuation
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.LogPartialDerivative
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.WittTubes
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable (p : ℕ) [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tube_exists_witt_at_point : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverBaseAt.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb hH O _ _ _ Vp hAC hF1 w hw hwχ
  obtain ⟨hT, -, -, -, hN, hL, hoi, -, hSnc, -⟩ := hH
  obtain ⟨j, hj, hcen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_chart_point_centred_at X K W ν hN χ L γ hL O Vp hAC hF1 w hw hwχ
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogPartialDerivative.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨τb, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.exists_corresponding_tilt_point Vp hAC χ j hj
  obtain ⟨ρ', hρ', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.tower_lift_unique p s T hT tb.Vb (tb.colour χ.C L) Jb hSnc O Vp (tb.point τb)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.tilt_point_generic_off_color hL tb Vp τb hc.1) Θ.m
  obtain ⟨M, hM⟩ := Ideal.exists_maximal O
  let x : Spec (CommRingCat.of O) := (⟨M, hM.isPrime⟩ : PrimeSpectrum O)
  have hx : IsClosed ({x} : Set (Spec (CommRingCat.of O))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 hM
  refine ⟨ρ'.base x, j, τb, hj, hc, hcen, ρ', hρ', fun x' hx' => ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.closed_point_unique Vp x x' hx hx']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tube_exists_witt : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ExistsTubePointOverBase.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb hH w hw hwχ
  obtain ⟨O, _, _, _, Vp, hAC, hF1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.existsUncountablePerfectValuation.{u} p
  obtain ⟨y, j, τb, h1, h2, h3, h4⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tube_exists_witt_at_point p s T Θ X J K W ν χ L γ tb Jb hH O Vp hAC hF1 w hw hwχ
  exact ⟨y, O, inferInstance, inferInstance, inferInstance, Vp, hAC, hF1, j, τb, h1, h2, h3, h4⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.WittTubes
