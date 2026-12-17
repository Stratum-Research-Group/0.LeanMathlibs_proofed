import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.TrivialPresentationChain
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Mathlib
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationIntegrality
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.NormalizedTube
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.FormUniformizer
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadData
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.PointedAffineCurve
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CurveValuation
import Desingularization.SemistableReduction.LevelModels.UnimodularSimplices.RationalConeSpan
import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.ChartNormalization
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.SemistableCharts.ValuationCenter
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_normalizedBlowup_of_one_mem {W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace vk K} (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf W J) {R : Subalgebra vk.integer K}
    (hR : R ∈ W) (h1 : (1 : K) ∈ J R) : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup W J := by
  obtain ⟨A, hA, hRA, -⟩ := Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.exists_isAffineChart_of_mem hW hR
  have hnA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A = A :=
    le_antisymm (Algebra.adjoin_le fun x hx => hA.2.2 x hx) (Desingularization.SemistableReduction.SemistableCharts.ChartSections.le_normalization A)
  have hnor : ∀ x : K, IsIntegral R x → x ∈ R :=
    fun x hx => Desingularization.SemistableReduction.SemistableCharts.ChartSections.mem_of_isIntegral_of_mem_spec_normalization (A := A) (by rw [hnA]; exact hRA) hx
  have e1 : Algebra.adjoin vk.integer ((R : Set K) ∪ (fun f => f / 1) '' J R) = R := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨f, hf, rfl⟩)
      · exact hx
      · show f / 1 ∈ R
        rw [div_one]
        exact Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.apply_subset_of_isCoherentIdealSheaf hW hJ hR hf
    · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have e2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization R = R :=
    le_antisymm (Algebra.adjoin_le fun x hx => hnor x hx) (Desingularization.SemistableReduction.SemistableCharts.ChartSections.le_normalization R)
  exact ⟨R, hR, 1, h1, one_ne_zero, R, by rw [e1, e2], Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_self (Desingularization.SemistableReduction.SemistableCharts.ValuationCenter.isLocalSubalgebra_of_mem hW hR),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_refl R⟩

end Desingularization.SemistableReduction.SemistableCharts.ValuationCenter
