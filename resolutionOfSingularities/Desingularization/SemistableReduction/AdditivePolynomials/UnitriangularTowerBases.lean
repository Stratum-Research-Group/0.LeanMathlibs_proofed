import Desingularization.SemistableReduction.AdditivePolynomials.LeadingTermPreservation
import Desingularization.SemistableReduction.AdditivePolynomials.MonicTriangularBasis
import Desingularization.SemistableReduction.AdditivePolynomials.VanishingPrefixSubtower
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AdditivePolynomials.GenericUnitriangularMatrix

universe u

namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem unitriangularTowersAndMonicTriangularBases : UnitriangularTowersAndMonicTriangularBases.{u} :=
  ⟨fun m => ⟨revLex m, isIncreasingOnVariables_revLex m⟩,
   fun κ _ m => ⟨numBelowDiag m, unitriangularTower κ m, fun R _ _ => points_unitriangularTower κ m R⟩,
   fun _ _ _ _ _ T => ⟨vanishingPrefixSubtower T, fun R _ _ => vanishingPrefixSubtower_points T R⟩,
   fun _ _ hmo _ _ O V g hg hgO h => hasMonicTriangularBasisOver_map_linearSubst hmo O V g hg hgO h,
   fun _ mo _ _ _ _ φ O J hJ hφ => hasMonicTriangularBasisOver_spanMap φ mo O J hJ hφ⟩

end Desingularization.SemistableReduction.AdditivePolynomials
