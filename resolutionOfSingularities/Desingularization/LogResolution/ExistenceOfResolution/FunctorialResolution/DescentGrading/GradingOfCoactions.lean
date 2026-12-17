import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.ExistenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.GradingOfCoactions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.descent_grading_of_coactions {p : ℕ} [Fact p.Prime] (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.NormalizationCarriesCoaction.{u} p) (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LastTowerStageCarriesCoaction.{u} p) (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.IdealHomogeneousUnderCoaction.{u} p)
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.CoactionTransfersAlongLift.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.DescentGradingExists.{u} p := by
  intro Tr hTr κ E Er q t U hF hUp hκ hr hE hRun Nu ν hν φ hφ
  have hRH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U := ⟨hTr, hF, hUp, hκ, hr, hE, hRun⟩
  obtain ⟨cN, hcN, hcNu⟩ := hN E Er q t hF hUp Nu ν hν
  obtain ⟨cW, hcW, hcWu⟩ := hW Tr κ E Er q t U hRH
  obtain ⟨cY, hcY, hcYW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.restricted_coaction_exists_of_homogeneous hH Tr κ E Er q t U hRH cW hcW hcWu
  obtain ⟨cY', hcY', hφ'⟩ := hP Tr κ E Er q t U hRH Nu ν hν φ hφ cN hcN hcNu cW hcW hcWu cY hcY hcYW
  exact ⟨cN.toGrading, cY'.toGrading, cN.toGrading_isAdmissible hcN, cY'.toGrading_isAdmissible hcY', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.isGradingHom_of_isWeightedOver Er q cN _ hcNu,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.toGrading_isHom cN cY' φ hφ'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.GradingOfCoactions
