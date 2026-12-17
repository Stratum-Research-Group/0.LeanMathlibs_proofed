import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LocalRefinementOfStableCharts
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.TerminalPoints.LocalUniformizationImpliesResolution
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.LocalUniformization.ResolutionBasic
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.ResolutionTheorems

universe u

theorem localRefinementUpToDim (h : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) :
    Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.localRefinementUpToDim_of_existsStableChart h k p n (Desingularization.SemistableReduction.strong_embedded_local_uniformization k p n)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.ResolutionTheorems
