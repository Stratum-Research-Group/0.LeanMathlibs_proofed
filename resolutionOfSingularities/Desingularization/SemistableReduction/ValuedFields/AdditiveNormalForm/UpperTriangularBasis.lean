import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.RevLexOrder
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.EchelonBasis
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.TruncatedTower
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.SubstitutionMatrix

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

theorem exists_upperTriangular_basis : basicTower.{u} :=
  ⟨fun m => ⟨revLexOrder m, isMonomialOrder_revLex m⟩,
   fun κ _ m => ⟨newtonPolygon m, fullTower κ m, fun R _ _ => image_eq κ m R⟩,
   fun _ _ _ _ _ T => ⟨truncatedTower T, fun R _ _ => image_truncation_eq T R⟩,
   fun _ _ hmo _ _ O V g hg hgO h => integralBasis_map_substitution hmo O V g hg hgO h,
   fun _ mo _ _ _ _ φ O J hJ hφ => basis_ext φ mo O J hJ hφ⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
