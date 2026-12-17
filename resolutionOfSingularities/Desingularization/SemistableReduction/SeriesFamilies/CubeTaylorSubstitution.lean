import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.TaylorSubstitutionCompatibility
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem cubeTaylorMapsSubstitution_of_taylorBallProperties (hB : SubalgebraSpectrumProperties k) (hNF : NormalizationFinite k) (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k)
    (hLogChartBallPresentationProps : LogChartBallPresentationProperties k) (hST : LogSubmersiveTaylorSubstitution k) : CubeTaylorMapsSubstitution k := by
  intro K K' _ _ _ _ i ι _ v N R π g π' hQ hR hg hg0 hπ R' hR's hd hπ' C₀ C' τ τ' hτ0 hτT hτ'0 hτ'T
  obtain ⟨A₀, -, -, -, hR', -⟩ := CubeTaylorMapsSubstitution.exists_chart_mem_spec_normalize_adjoin_of_mem_spec hB hNF i v N R g hQ hR hg R' hR's hd
  refine ⟨?_, ?_⟩
  · exact CubeTaylorMapsSubstitution.exists_taylor_apply_map_eq_subst_mapCoeffs hSA hDeformationExtension hLogChartBallPresentationProps i R π g R' π' hR hg hg0 hπ hR' hd hπ' C₀ C' τ τ'
      hτ0 hτT hτ'0 hτ'T
  · exact CubeTaylorMapsSubstitution.exists_mapCoeffs_taylor_eq_subst_taylor_apply_map hB hNF hDeformationExtension hK hLogChartBallPresentationProps hST i v N R π g π' hQ hR hg hg0 hπ R' hR's hd hπ'
      C₀ C' τ τ' hτ0 hτT hτ'0 hτ'T

end Desingularization.SemistableReduction.BallFamilies
