import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.TeichmullerLiftPairing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormUntiltBoundSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltPairOfTiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltPairOfTiltPairSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untilt_pair_of_tilt_pair_of_charts (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hB5 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc V Λ kb) (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound V Λ kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt V Λ kb := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb hH P₁ P₂ τ₁ τ₂ hC₁ hC₂ hPPT
  obtain ⟨hch, -, hchb, -, hred, hRC, -, -, hMP⟩ := hH
  obtain ⟨j₁, σ₁, hP₁, hσ₁, hc₁⟩ := hC₁
  obtain ⟨j₂, σ₂, hP₂, hσ₂, hc₂⟩ := hC₂
  obtain ⟨Q₁, k₁, hQ₁, hk₁, hCQ₁, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.exists_untiltPoint_isChartLiftOf_of_isChartTiltOf V hAC red D hRC τ₁ σ₁ hσ₁
  obtain ⟨Q₂, k₂, hQ₂, hk₂, hCQ₂, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.exists_untiltPoint_isChartLiftOf_of_isChartTiltOf V hAC red D hRC τ₂ σ₂ hσ₂
  have s1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.paired_of_teichmuller_lift V hB5 hAC D T Tb hch hMP P₁ j₁ hP₁ Q₁ k₁ hQ₁ σ₁ hk₁ hσ₁.2.2.1 hc₁
  have s3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt.paired_of_teichmuller_lift V hB5 hAC D T Tb hch hMP P₂ j₂ hP₂ Q₂ k₂ hQ₂ σ₂ hk₂ hσ₂.2.2.1 hc₂
  have s2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair.untiltPair_of_tiltPair_of_corresponds V hVT hAC hF1 red hred D hRC T Tb hchb hMP τ₁ τ₂ σ₁ σ₂ hσ₁ hσ₂ Q₁ Q₂ k₁ k₂ hQ₁ hQ₂
    hk₁ hk₂ hCQ₁ hCQ₂ hPPT
  intro d h hh hi hlt
  exact s3.1 d h hh hi (s2 d h hh hi (s1.2 d h hh hi hlt))

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair
