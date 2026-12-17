import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesConditionOnPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ReesConditionTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltReesCondition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltReesCondition
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.reesConditionIffTiltReesCondition_of_both_implications (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ)
    (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb) (hI : UntiltReesConditionOfTilt V Λ kb hB) (hO : TiltReesConditionOfUntilt V Λ kb hB) :
    CenterLeIffTiltCenterLeOnChart.ReesConditionIffTiltReesCondition V Λ kb hB := by
  intro hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb hch hsub hchb hsubb hred hRC hπ hπb hMP P₁ P₂ τ₁ τ₂ R₁ R₂ Rb₁ Rb₂
    hC₁ hC₂ _ _ _ _
  have hH : DoubleChartTubeHypotheses V t F Fb red D T Tb := ⟨hch, hsub, hchb, hsubb, hred, hRC, hπ, hπb, hMP⟩
  exact ⟨fun h => hO hAC hF1 K Kb jj F Fb red D T Tb hH P₁ P₂ τ₁ τ₂ hC₁ hC₂ h,
    fun h => hI hAC hF1 K Kb jj F Fb red D T Tb hH P₁ P₂ τ₁ τ₂ hC₁ hC₂ h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.reesConditionIffTiltReesCondition_of_normBounds (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb)
    (hReesPrimesConstantOnPolydisc : ReesPrimesConstantOnPolydisc V Λ kb hB) (hVT : TiltIntegralClosureOfNormBound V Λ kb hB) (hVU : UntiltIntegralClosureOfNormBound V Λ kb hB)
    (hTiltReesPrimesEq : TiltReesPrimesEqOfMaxNormConstOnPolydisc V Λ kb hB) : CenterLeIffTiltCenterLeOnChart.ReesConditionIffTiltReesCondition V Λ kb hB :=
  reesConditionIffTiltReesCondition_of_both_implications V Λ kb hB hF1 (untiltReesConditionOfTilt_of_reesPrimesConstantOnPolydisc V Λ kb hB hReesPrimesConstantOnPolydisc hVT) (tiltReesConditionOfUntilt_of_normBound V Λ kb hB hVU hTiltReesPrimesEq)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
