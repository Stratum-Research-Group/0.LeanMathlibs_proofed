import Desingularization.LogResolution.RegularSystemMonomials.LogChartPredicates
import Desingularization.SemistableReduction.SeriesFamilies.FormallyUnramifiedCharts
import Desingularization.SemistableReduction.LogChartAlgebra.EtaleOfFormallyUnramified
import Desingularization.SemistableReduction.LogChartAlgebra.SaturatedMonoidAlgebraNormal
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

theorem isLogChartOfUnramified (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : Desingularization.LogResolution.RegularSystemMonomials.IsLogChartOfUnramified k := by
  intro K _ _ π A r c d e Q y W a₀ hAfg hspan hQfg hsat hcl hunr hlin ha₀ hgen hrad
  obtain ⟨hle, hfu⟩ := hunr
  have : IsIntegrallyClosed ↥(LogCharts.monomialSubalgebra e Q y W) :=
    LogCharts.saturatedMonoidAlgebraIsNormal k K r c d e Q y W hQfg hsat hcl hlin
  have hchart :=
    UnramifiedOverMonoidAlgebraGood.isChart_and_isEtaleInclusion_of_formallyUnramified
      LogCharts.etaleOfFormallyUnramifiedOverNormalDomain
      (LogCharts.monomialSubalgebra e Q y W) A hle
      (UnramifiedOverMonoidAlgebraGood.monomialSubalgebra_fg e Q y W hQfg) hAfg hspan hfu
  exact ⟨hchart.1, hQfg, hsat, hcl, ⟨hle, hchart.2⟩, hlin, ha₀, hgen, hrad⟩

end Desingularization.LogResolution.RegularSystemMonomials
