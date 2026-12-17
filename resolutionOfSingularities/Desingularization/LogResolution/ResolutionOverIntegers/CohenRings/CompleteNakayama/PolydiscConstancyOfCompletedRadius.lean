import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CompletedRadiusPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolydiscConstancyPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.IdealNormConstancy
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace PolydiscConstancy

theorem isConstantOnPolydiscsOfCompletedRadius_of_idealNormConstant (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ)
    (hU : IdealNormConstantOnPolydisc V Λ kb hB) (hT : TiltPolydiscConstOfUntiltPolydiscConst V Λ kb hB) : IsConstantOnPolydiscsOfCompletedRadius V Λ kb hB := by
  intro hAC K Kh Kb _ _ _ _ _ _ _ _ _ jj r F T ι X Th r₀ O' Ob J Jb hch hM hH2 D hD
  obtain ⟨zc, x, γ, hzc, hprod, hr₁, hr₀, hx, hα, hu⟩ := hch D hD
  obtain ⟨I, hI, hUn⟩ := hU hAC K Kh Kb jj r F T.toTiltPairWithChartBasis ι X Th r₀ O' J D zc x γ hD hzc hprod hr₁ hr₀ hx hα hu
    hM.1.1 hM.2.1 hH2
  refine ⟨r₀, γ, I, hI, hα, fun i hi => ?_, hUn, ?_⟩
  · have h1 := D.C.α_pos i hi
    rw [hα i] at h1
    rcases Nat.eq_zero_or_pos (γ i) with h | h
    · rw [h, Nat.mul_zero] at h1; omega
    · exact h
  · exact hT hAC Kh Kb (jj + r) T.toTiltPairWithChartBasis O' Ob J Jb hM D hD r₀ γ I hI hα hUn

end PolydiscConstancy

theorem isConstantOnPolydiscsOfCompletedRadius_of_chartAxioms (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red s t φ)
    (hBΛ : ChartAxioms Λ) (hVa : VarietyProperties Λ) (hId : IdealSheafProperties Λ) (hPF : ValuativePointProperties Λ) (hT : TiltPolydiscConstOfUntiltPolydiscConst V Λ kb hB) : IsConstantOnPolydiscsOfCompletedRadius V Λ kb hB :=
  PolydiscConstancy.isConstantOnPolydiscsOfCompletedRadius_of_idealNormConstant V Λ kb hB (idealNormConstantOnPolydisc_of_frobeniusLiftBase V Λ kb hB hBΛ hVa hId hPF) hT

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
