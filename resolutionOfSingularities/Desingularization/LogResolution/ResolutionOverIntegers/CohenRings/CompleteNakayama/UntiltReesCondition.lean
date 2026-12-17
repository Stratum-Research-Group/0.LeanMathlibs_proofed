import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.UntiltReesConditionOfTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.untiltReesConditionOfTilt_of_reesPrimesConstantOnPolydisc (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) (hReesPrimesConstantOnPolydisc : ReesPrimesConstantOnPolydisc V Λ kb hB) (hVT : TiltIntegralClosureOfNormBound V Λ kb hB) :
    UntiltReesConditionOfTilt V Λ kb hB := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb hH P₁ P₂ τ₁ τ₂ hC₁ hC₂ hPPT
  obtain ⟨hch, -, hchb, -, hred, hRC, -, -, hMP⟩ := hH
  obtain ⟨j₁, σ₁, hP₁, hσ₁, hc₁⟩ := hC₁
  obtain ⟨j₂, σ₂, hP₂, hσ₂, hc₂⟩ := hC₂
  obtain ⟨Q₁, k₁, hQ₁, hk₁, hCQ₁, -, -⟩ := UntiltReesConditionOfTilt.exists_isChartLift_isTeichmullerLift V hB hAC D τ₁ σ₁ hσ₁
  obtain ⟨Q₂, k₂, hQ₂, hk₂, hCQ₂, -, -⟩ := UntiltReesConditionOfTilt.exists_isChartLift_isTeichmullerLift V hB hAC D τ₂ σ₂ hσ₂
  have a1 := UntiltReesConditionOfTilt.untiltReesCondition_teichmullerPartner_and_symm V hB hReesPrimesConstantOnPolydisc hAC D T Tb hch hMP P₁ j₁ hP₁ Q₁ k₁ hQ₁ σ₁ hk₁ hσ₁.2.1 hc₁
  have a3 := UntiltReesConditionOfTilt.untiltReesCondition_teichmullerPartner_and_symm V hB hReesPrimesConstantOnPolydisc hAC D T Tb hch hMP P₂ j₂ hP₂ Q₂ k₂ hQ₂ σ₂ hk₂ hσ₂.2.1 hc₂
  have a2 := UntiltReesConditionOfTilt.untiltReesCondition_of_tiltReesCondition_teichmuller V hB hVT hAC hF1 red hred D hRC T Tb hchb hMP τ₁ τ₂ σ₁ σ₂ hσ₁ hσ₂ Q₁ Q₂ k₁ k₂ hQ₁ hQ₂
    hk₁ hk₂ hCQ₁ hCQ₂ hPPT
  intro d h hh hi hlt
  exact a3.1 d h hh hi (a2 d h hh hi (a1.2 d h hh hi hlt))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
