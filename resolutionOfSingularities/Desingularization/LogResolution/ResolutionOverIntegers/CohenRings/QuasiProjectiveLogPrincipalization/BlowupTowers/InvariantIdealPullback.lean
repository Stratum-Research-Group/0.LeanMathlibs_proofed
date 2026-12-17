import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.OrderReductionOnFrames
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TowerExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.IdealNormOnUnitDisc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CenterOfLyingOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroRootGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DominationComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.HomogeneousChartUnion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e mt : ℕ} (sb : Fin e → Λ) (tb : Fin mt → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.invariantIdeals_stableUnderPullback (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : StablePullbackOnTorusFrames Λ p κ red sb tb φ := by
  intro K _ _ _ j F O _ _ _ Vp hO V V' T I J r₀ hw _ hop hs
  have hV := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hO.1
  have hI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hO.1
  have hM := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hO.1 hFN
  have hover : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V' V := fun R hR => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep.exists_dominates_of_mem_normalizedBlowup (hop.1 hR)
  rcases V.eq_empty_or_nonempty with hV0 | hVne
  · have e : V' = ∅ := by
      ext R
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hR
      obtain ⟨R₀, hR₀, -⟩ := hover R hR
      rw [hV0] at hR₀
      exact hR₀
    rw [e]
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion.isCoherentIdeal_isHomogeneousIdeal_isCosupportedIn_empty F.G _ _
  have hVv := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw hVne
  have hop' : IsOpenSubspace V' V' := ⟨subset_rfl, hop.2⟩
  obtain ⟨W, hW, hVW⟩ := hw.1
  have hXv : IsNormalVariety F.X := (hM.var (hM.self F).1).1
  have hVX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X := fun R hR => (hM.var hW).2.2.1.1 R (hVW.1 hR)
  obtain ⟨hid, hcos, -⟩ := hI.pull_idl hVv hop' hover hs.1
  refine ⟨hid, ?_, ?_⟩
  · intro A hA hGA hAV
    have hinv := (hI.pull_idl hVv (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion.isOpenSubspace_homogeneousChartUnion_self F.G V')
      (fun R hR => hover R (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion.homogeneousChartUnion_subset F.G V' hR)) hs.1).2.2 F.G hw.2.2.1 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.HomogeneousChartUnion.homogeneousChartUnion_isCoveredByHomogeneousCharts F.G V') hs.2.1
    exact hinv A hA hGA (fun R hR => ⟨A, hA, hGA, hR, hAV⟩)
  · intro R hR
    have e : pullback V (pullback F.X F.π) R = pullback F.X F.π R :=
      hI.pull_pull hXv hVv hVX (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hop' hR) (hover R hR)
    rw [← e]
    exact hcos _ hs.2.2 R hR

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
