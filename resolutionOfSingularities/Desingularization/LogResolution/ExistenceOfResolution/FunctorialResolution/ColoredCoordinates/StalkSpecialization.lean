import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.RegularStalk
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfPrincipalBoundary.RadicalSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.LogCoordinateUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.StalkUnits
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.UntiltNormJacobian.PartialRegularSystem
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.RegularSystemOfParametersDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredCoordinates.StalkSpecialization
open AlgebraicGeometry CategoryTheory Topology

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredCoordinates.isUnit_stalkSpecializes_iff (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) {y' y : S} (h : y' ⤳ y) (a : S.presheaf.stalk y) :
    IsUnit ((S.presheaf.stalkSpecializes h).hom a) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point y') (M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom a)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.isUnit_stalkSpecializes_iff_exists_inverse_in_modelPoint k K S M y y' h a]
  have hmem : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom a) ∈ M.point y' := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.toFunctionField_stalkSpecializes h a]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.mem_pt_toFunctionField M y' _
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.exists_mul_eq_one_iff_isUnitIn hmem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredCoordinates.functionField_germ_eq_of_specializes {y' y : S} (h : y' ⤳ y) (f : Γ(S, ⊤)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y').hom (S.presheaf.germ ⊤ y' trivial f) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom (S.presheaf.germ ⊤ y trivial f) := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.toFunctionField_stalkSpecializes h]
  congr 1
  exact (TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf (U := ⊤) trivial h f).symm

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ColoredCoordinates.StalkSpecialization
