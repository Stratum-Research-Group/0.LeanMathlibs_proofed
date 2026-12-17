import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedChartAwayOfDvdLogCoords
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart   

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.existsGradedChartAt (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsGradedStrictChartWithDimension Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ExistsGradedChartAt Λ p κ red s t φ := by
  intro hB K _ _ _ j F W V R hW hV hInv hRV hs h1 T hT
  have : IsNoetherianRing Λ := hB.noeth
  have hg : GradingProperties Λ := gradingProperties_of_chartAxioms (k := Λ) (chartAxioms_of_isNoetherianRing Λ)
  obtain ⟨c, hRc, hci, -, 𝒢, hwt, hσ⟩ := hZ p κ red e m s t φ hB K j F W V R hW hV hInv hRV hs h1
  have hAR : c.A ≤ R := le_of_mem_spec hRc
  have hbot : F.G.IsHomogeneous (⊥ : Subalgebra Λ K) := by
    intro x hx
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx
    refine Submodule.mem_iSup_of_mem 0 ⟨?_, ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ F.G.one
    · exact Subalgebra.algebraMap_mem _ r
  have hBi := hg.adjoin (S := (T : Set K)) hbot (fun f hf => (hT f hf).2)
  have hBeq : Algebra.adjoin Λ (((⊥ : Subalgebra Λ K) : Set K) ∪ (T : Set K)) = Algebra.adjoin Λ (T : Set K) := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra Λ K) ≤ _) hx)
        Algebra.subset_adjoin)
    · exact Algebra.adjoin_mono Set.subset_union_right
  rw [hBeq] at hBi
  obtain ⟨f, hfA, ⟨l, hfl⟩, hfu, hBf⟩ := hg.spread hci hBi (Subalgebra.fg_adjoin_finset T) hRc
    (Algebra.adjoin_le fun x hx => (hT x hx).1)
  obtain ⟨D, hD⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedChartAway.exists_chartAt_containing_adjoinInv_of_isUnitIn hg F.toEquivariantBoundaryVariety V R h1 c hRc hci 𝒢 hwt hσ ⟨f, hfA⟩ l hfl hfu
  exact ⟨D, fun x hx => hD x (hBf (Algebra.subset_adjoin hx))⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
