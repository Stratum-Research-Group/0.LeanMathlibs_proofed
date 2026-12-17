import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.GenericConjugateOrigin
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem fibersOverExtensions_of_charP {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) : FiberThroughOriginOverExtensions k p := by
  intro j P _ _ _ G β hH
  have hB : ∀ m, _ := fun m => RecenteredComposition.isBdd_coe G (β m)
  refine ⟨fun Q _ _ _ i hi => ?_, fun ρ hρ => ?_, fun H _ _ _ T₁ T₂ d hd hPt hne => ?_,
    fun ρ Δ hρ hΔ => ?_⟩
  · exact RecenteredComposition.fiberThroughOrigin_map_eq_image hFZ hH.big hB hH.jc Q i hi
  · exact RecenteredComposition.fiberThroughOrigin_norm_le_finite hFZ hH.big hB hH.jc hρ
  · exact RecenteredComposition.exists_ne_zero_mem_fiber_of_ne hFZ G β hH H T₁ T₂ d hd hPt hne
  · exact RecenteredComposition.genericConjugateOrigin_of_isDeckSet hFZ G β hH ρ Δ hρ hΔ

end Desingularization.SemistableReduction.UniversalPolydiscs
