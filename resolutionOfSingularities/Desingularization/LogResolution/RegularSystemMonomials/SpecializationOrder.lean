import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecialization
import Desingularization.SemistableReduction.FunctionFieldModels.ChartSubalgebraSpectrum
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.RegularSystemMonomials

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.SingularLocusIdeals

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pt_le_iff_specializes [Desingularization.PerfectBaseField k] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (x y : S) :
    M.stalkSubalgebra x ≤ M.stalkSubalgebra y ↔ y ⤳ x := by
  constructor
  · intro h
    rw [specializes_iff_forall_open]
    intro s hs hxs
    obtain ⟨W, hW, hxW, hWs⟩ :=
      AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (U := (⟨s, hs⟩ : S.Opens)) hxs
    have hη : genericPoint S ∈ W :=
      ((genericPoint_spec S).mem_open_set_iff W.isOpen).mpr ⟨x, trivial, hxW⟩
    have hA : Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra M W hη ≤
        M.stalkSubalgebra y :=
      (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.sectionsSubalgebra_le_stalkSubalgebra
        M hxW).trans h
    obtain ⟨R, ⟨hR, hdom⟩, -⟩ :=
      Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates
        (Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.isLocalSubalgebra_stalkSubalgebra
          M y) hA
    obtain ⟨z, hzW, hz⟩ :=
      Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.exists_stalkSubalgebra_eq_of_mem_spec
        M hW hη hR
    have hzy : z = y :=
      Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k K S M
        (M.stalkSubalgebra y) z y
        (Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k K S M y)
        (hz ▸ hdom)
        (Desingularization.SemistableReduction.SchemeModels.Domination.dominates_refl _)
    exact hWs (hzy ▸ hzW)
  · intro h
    exact Desingularization.SemistableReduction.SchemeModels.StalkSpecialization.stalkSubalgebra_le_of_specializes
      M h

end Desingularization.LogResolution.RegularSystemMonomials
