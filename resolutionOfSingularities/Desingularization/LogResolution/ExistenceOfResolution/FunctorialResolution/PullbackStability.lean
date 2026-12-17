import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.PointsDescend
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.StabilityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PullbackStability
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.moveStablePullback_of_pointsDescend (p : ℕ) [Fact p.Prime] (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.PointsDescend.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.MoveStablePullback.{u} p := by
  intro sB Bs s X ρ s' X' ν hπ I hI O _ _ _ Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hmv
  obtain ⟨χB, LB, γB, jB, jB', hB, hop, hjB, hjB', hIm, hIm', hSC, hd⟩ := hmv
  obtain ⟨χV, LV, γV, jV, hV, -, hjV, hIV⟩ := hD s s' X X' ν hπ O Vp hAC hSF χ L γ hχ j hj
  obtain ⟨χV', LV', γV', jV', hV', -, hjV', hIV'⟩ :=
    hD s s' X X' ν hπ O Vp hAC hSF χ' L' γ' hχ' j' hj'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp ν I χ j χV jV hIV, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp ν I χ' j' χV' jV' hIV']
  refine hI O Vp hAC hSF χV LV γV hV χV' LV' γV' hV' jV jV' hjV hjV'
    ⟨χB, LB, γB, jB, jB', hB, hop, hjB, hjB', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_of_comp hIV hIm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.isImagePoint_of_comp hIV' hIm', hSC, ?_⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.untiltIdealNorm_comap Vp ν X.π χ j χV jV hIV, ← hπ]
  exact hd

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PullbackStability
