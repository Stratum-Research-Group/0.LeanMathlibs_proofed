import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.PrincipalChartCenters
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PairChartOfBothDirections
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.pair_chart_of_both_directions (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt V Λ kb) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesConditionOfUntilt V Λ kb) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.CentersCompareOnPrincipalCharts V Λ kb := by
  intro hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb hch hsub hchb hsubb hred hRC hπ hπb hMP P₁ P₂ τ₁ τ₂ R₁ R₂ Rb₁ Rb₂
    hC₁ hC₂ _ _ _ _
  have hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DoubleChartTubeHypotheses V F Fb red D T Tb := ⟨hch, hsub, hchb, hsubb, hred, hRC, hπ, hπb, hMP⟩
  refine ⟨?_, ?_⟩
  · intro h
    exact hO hAC hF1 K Kb jj F Fb red D T Tb hH P₁ P₂ τ₁ τ₂ hC₁ hC₂ h
  · intro h
    exact hI hAC hF1 K Kb jj F Fb red D T Tb hH P₁ P₂ τ₁ τ₂ hC₁ hC₂ h

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PairChartOfBothDirections
