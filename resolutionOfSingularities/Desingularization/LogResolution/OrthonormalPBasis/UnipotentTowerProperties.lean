import Desingularization.LogResolution.OrthonormalPBasis.LeadingTermPreservation
import Desingularization.LogResolution.OrthonormalPBasis.MonicTriangularBasis
import Desingularization.LogResolution.OrthonormalPBasis.ZeroPrefixSubstitution
open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AdditivePolynomials.GenericUnitriangular

universe u

namespace Desingularization.LogResolution.AdditivePolynomials

theorem unipotentCoordinateTower_properties : UnipotentTowerIntegralBasisProperties.{u} :=
  ⟨fun m => ⟨revLex m, isVariableOrderMonotone_revLex m⟩,
   fun κ _ m => ⟨numBelowDiag m, unitriangularTower κ m, fun R _ _ => unitriangularTower_points κ m R⟩,
   fun _ _ _ _ _ T => ⟨restrictZeroPrefix T, fun R _ _ => restrictZeroPrefix_points T R⟩,
   fun _ _ hmo _ _ O V g hg hgO h => hasIntegralMonicTriangularBasis_map_linearSubst hmo O V g hg hgO h,
   fun _ mo _ _ _ _ φ O J hJ hφ => hasIntegralMonicTriangularBasis_spanMap φ mo O J hJ hφ⟩

end Desingularization.LogResolution.AdditivePolynomials
