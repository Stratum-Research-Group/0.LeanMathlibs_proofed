import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousChartQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CubeWeightIdealBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ComapBaseDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightIdealNormOnMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightIdealProductGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousChartCover
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousChartCover.torusQuotientCoveredByHomogeneousCharts_of_gradingProperties (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupIsVariety k)
    (hO : OpenSubsetIsVariety k) (hQuotHomogChartIsHomog : QuotientOfHomogeneousChartIsHomogeneousChart k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeWeightIdealDescent.TorusQuotientCoveredByHomogeneousCharts k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ H _ hcube
  have hS := (blowupOfWeightIdealProductIsCovered_of_varietyProperties k hV hN hO (weightIdealProductIsCoherent_of_gradingProperties k hB hG hI) (weightIdealProductIsHomogeneous_of_gradingProperties k hB hG hI)
    K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H).2.2
  have hr : 0 < r := H.2.2.2.2.2.2.2.1
  intro R hR
  obtain ⟨R', hR', rfl⟩ := hR
  obtain ⟨B, hBc, hBi, hR'B, hBS⟩ := hS R' hR'
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR'
  obtain ⟨d, u, hu, hU0⟩ := HomogeneousGeneratorUnits.exists_isUnitIn_mem_piece_snoc hB H R0 hR0
  obtain ⟨B2, hB2c, hB2i, hR'B2, hB2B, hB2u⟩ := TorsorBlowupDescent.exists_isHomogeneous_chart_isUnitIn hB hG hBc hBi hR'B hu (isUnitIn_of_le hdom.1 hU0)
  obtain ⟨hT1, hT2, -, -, -, hT6, hCubeChartHomog⟩ := hcube
  obtain ⟨hAc, hAi, hAq⟩ := hQuotHomogChartIsHomog K' K'' l X'.F.G X''.F.G T hT1 hT2 hT6 hCubeChartHomog B2 u _ hB2c hB2i hB2u hu
    (by simp only [Fin.snoc_last]; exact_mod_cast hr)
  refine ⟨comapBase (K := K') B2, hAc, hAi, ?_, ?_⟩
  · rw [← hAq]; exact ⟨R', hR'B2, rfl⟩
  · rw [← hAq]; exact Set.image_mono (hB2B.trans hBS)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HomogeneousChartCover
