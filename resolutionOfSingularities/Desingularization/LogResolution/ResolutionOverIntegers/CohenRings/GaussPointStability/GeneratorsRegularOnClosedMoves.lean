import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallLiftNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UnitBallSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveCenterCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartIdealGeneration
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.existsGeneratorsRegularOnClosedMoves_of_existsChart [IsLocalRing k] (hC : ClosedMoveCenterChart.ExistsChartContainingClosedMoveCenters k) : ClosedMoveSupremum.ExistsGeneratorsRegularOnClosedMoves k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB hBaseWellBehaved hAC hCy F₀ N l X' hbase hbig J hJ P hP
  obtain ⟨A, hA, hAX, hcen⟩ := hC K K' p O V κ red _ mt sB t φB hBaseWellBehaved hAC hCy F₀ N l X' hbase hbig P hP
  obtain ⟨S, hSfin, hSA, ⟨f0, hf0S, -⟩, hJS⟩ := hJ.1 A hA hAX
  have sep := X'.F.var.2
  have cen : ∀ Q : UntiltPoint V k K' t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q false → ∃ R0 ∈ spec A,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R0 ∧
      ∀ R' ∈ X'.F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R' → R' = R0 := by
    intro Q hQ
    obtain ⟨R0, hR0, hc0⟩ := hcen Q hQ
    refine ⟨R0, hR0, hc0, ?_⟩
    intro R' hR' hc'
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.center_unique hCy sep Q hR' (hAX hR0) hc' hc0
  refine ⟨hSfin.toFinset, ?_, ?_⟩
  · intro g hg Q hQ R hR hc
    obtain ⟨R0, hR0, hc0, hu⟩ := cen Q hQ
    obtain rfl := hu R hR hc
    exact le_of_mem_spec hR0 (hSA (hSfin.mem_toFinset.1 hg))
  · intro Q hQ
    obtain ⟨R0, hR0, hc0, hu⟩ := cen Q hQ
    have hSR : S ⊆ R0 := fun s hs => le_of_mem_spec hR0 (hSA hs)
    have hne : hSfin.toFinset.Nonempty := ⟨f0, hSfin.mem_toFinset.2 hf0S⟩
    obtain ⟨g, hg, hmax⟩ := hSfin.toFinset.exists_max_image (fun s => Q.seminorm s) hne
    refine ⟨⟨g, hg, ?_⟩, ?_⟩
    · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.untiltIdealNorm_le_of_valuation_le_generators hCy Q (hAX hR0) hc0 hu hSR (hJS R0 hR0) (Q.seminorm g)
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.valuation_nonneg Q g) (fun s hs => hmax s (hSfin.mem_toFinset.2 hs))
    · intro g' hg'
      refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.valuation_le_untiltIdealNorm_of_mem hCy Q (hAX hR0) hc0 hu hSR (hJS R0 hR0) ?_
      rw [hJS R0 hR0]
      exact Submodule.subset_span (hSfin.mem_toFinset.1 hg')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall
