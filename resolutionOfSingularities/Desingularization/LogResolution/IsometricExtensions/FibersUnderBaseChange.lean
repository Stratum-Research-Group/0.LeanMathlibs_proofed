import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.GenericConjugateToOrigin
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem fibersUnderBaseChange_of_finiteSeparableCommonZeros {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) : FibersUnderBaseChange k p := by
  intro j P _ _ _ G β hH
  have hB : ∀ m, _ := fun m => DeckSetTranslation.hasBoundedCoeffs_boundedSubalgebra G (β m)
  refine ⟨fun Q _ _ _ i hi => ?_, fun ρ hρ => ?_, fun H _ _ _ T₁ T₂ d hd hPt hne => ?_,
    fun ρ Δ hρ hΔ => ?_⟩
  · exact DeckSetTranslation.fiberThroughOrigin_map hFZ hH.big hB hH.jc Q i hi
  · exact DeckSetTranslation.finite_fiberThroughOrigin_norm_le hFZ hH.big hB hH.jc hρ
  · exact DeckSetTranslation.exists_mem_fiberThroughOrigin_of_agreeWithinDistance hFZ G β hH H T₁ T₂ d hd hPt hne
  · exact DeckSetTranslation.genericConjugateToOrigin_of_isDeckSet hFZ G β hH ρ Δ hρ hΔ

end Desingularization.LogResolution.FiberSystems
