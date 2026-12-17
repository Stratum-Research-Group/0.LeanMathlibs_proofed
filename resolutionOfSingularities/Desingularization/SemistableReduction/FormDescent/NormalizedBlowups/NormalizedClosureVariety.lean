import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.NormalizedClosureSeparated
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.CenterOfValuation
import Mathlib
import Desingularization.SemistableReduction.FormDescent.NormalizedBlowups.NormalizedModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableComponents
import Desingularization.SemistableReduction.FormDescent.Toroidalization.NormalizedComponentModels
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionOfFiniteNormalization
import Desingularization.SemistableReduction.FormDescent.Toroidalization.GenericFiberDisjointUnion
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem normalizedClosureIsVariety_of_chartFGAndHasFractionField (h1 : ChartFGAndHasFractionField.{u}) : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.NormalizedClosureIsVariety.{u} := by
  intro p _ k _ _ _ O _ _ _ g ι hg hR X₀ f _ _ _ _ h K _ _ G _ Mg γ hF hiso hs hn i
  have hsep : X₀.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  have hcomp : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f
  exact Desingularization.SemistableReduction.NormalizedBlowups.ChartSections.isSeparatedVariety_normalizedClosure g _ _ hR (h1 p k O g ι hg hR X₀ f h K G Mg γ hF hiso hs hn i)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
