import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableSncModel
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.VerticalSetting
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem restrictionIdealIsStablePrincipal (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] :
    Desingularization.SemistableReduction.LevelSubrings.RestrictionIdealIsStablePrincipal kk := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  exact Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.restrictionIdealIsStablePrincipal_of_goodNearSigma (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.restrictionPreservesStability kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.goodNearSigma kk p 0 hE)

theorem existsVerticalDilatation (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] :
    Desingularization.SemistableReduction.LevelSubrings.ExistsVerticalDilatation kk := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  exact Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.existsVerticalDilatation_of_monomialIdealProperties (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.integralClosure_properties kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizedBlowupProperties kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.stableUnderAddMulPow kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.restrictionPreservesStability kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.goodNearSigma kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.gluedChartSnc kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictStabilityProperties kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.monomialIdealProperties kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monomialIdealProperties kk p 0 hE)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
