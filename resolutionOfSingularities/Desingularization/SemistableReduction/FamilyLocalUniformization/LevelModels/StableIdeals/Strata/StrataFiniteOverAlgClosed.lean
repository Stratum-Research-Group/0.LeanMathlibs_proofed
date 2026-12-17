import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
import Desingularization.SemistableReduction.LevelModels.StableIdeals.Strata.StrataFiniteness
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.NormalCrossings
universe u

theorem strataFinite_of_isAlgClosed (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.StrataFinite kk := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties kk p 0 hE
  have hV := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.varietyProperties kk p 0 hE
  have hI := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties kk p 0 hE
  have hS := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties kk p 0 hE
  have hK := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.krullProperty kk p 0 hE
  intro B φ N E hG
  have hφI : Desingularization.LogRegularModels.IsCoherentIdeal B.space φ := hG.set.1.phi.1.1
  have hsncφ : ∀ R ∈ B.space, (1 : B.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.F.π R := by
    intro R hR h1
    obtain ⟨C, -, hC, -⟩ := hG.set.1.loc R hR h1
    exact ⟨C, hC⟩
  refine ⟨Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.finite_setOf_isStratumGenericPoint hB hV hI hS hK B hφI hsncφ, ?_, ?_⟩
  · intro ξ r r' h h'
    exact Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.rank_eq_of_isStratumGenericPoint hB hV hS B h h'
  · intro R hR h1 C hsnc
    exact Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.exists_isStratumGenericPoint_le hB hV hI hS B hφI hsncφ hR h1 C hsnc

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
