import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.NormalizationModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart
open Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups Desingularization.SingleBlowup Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
universe u
variable (k : Type u) [Field k]

def IdealEqSpanAffineSections : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)
  (I : S.IdealSheafData) (U : S.affineOpens) (hη : genericPoint S ∈ (U : S.Opens)) (x : S), x ∈ (U : S.Opens) →
  M.toIdealSheaf I (M.stalkSubalgebra x) = Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra x) (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M (U : S.Opens) hη '' (I.ideal U : Set Γ(S, (U : S.Opens))))

end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.NormalizedBlowupChart
