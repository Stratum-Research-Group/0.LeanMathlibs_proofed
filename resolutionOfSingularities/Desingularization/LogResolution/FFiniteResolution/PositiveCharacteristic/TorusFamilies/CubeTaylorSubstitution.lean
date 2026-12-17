import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TaylorMapCoeffsSubst
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeTaylorMapsSubstitution_of_taylorSubstitution (hB : SubalgebraSpecProperties k) (hNF : NormalizationFinite k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k)
    (hBallTranslationProperties : BallTranslationProperties k) (hST : TaylorSubstitutionOfLogSubmersive k) : CubeTaylorMapsSubstitution k := by
  intro K K' _ _ _ _ i ι _ v N R π g π' hQ hR hg hg0 hπ R' hR's hd hπ' C₀ C' τ τ' hτ0 hτT hτ'0 hτ'T
  obtain ⟨A₀, -, -, -, hR', -⟩ := CubeTaylorMapsSubstitution.exists_isAffineChart_mem_spec_normalization_cubeAlgebra hB hNF i v N R g hQ hR hg R' hR's hd
  refine ⟨?_, ?_⟩
  · exact CubeTaylorMapsSubstitution.exists_taylor_comp_eq_subst_mapCoeffs hSA hPowerSeriesHomExtensionLaws hBallTranslationProperties i R π g R' π' hR hg hg0 hπ hR' hd hπ' C₀ C' τ τ'
      hτ0 hτT hτ'0 hτ'T
  · exact CubeTaylorMapsSubstitution.exists_mapCoeffs_taylor_eq_subst hB hNF hPowerSeriesHomExtensionLaws hK hBallTranslationProperties hST i v N R π g π' hQ hR hg hg0 hπ R' hR's hd hπ'
      C₀ C' τ τ' hτ0 hτT hτ'0 hτ'T

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
