import Desingularization.LogResolution.HahnFieldEmbeddings.LocalSubalgebraPrinciples
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IdentityPrinciple
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

theorem memHenselizationIsPresented {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] : IdentityPrinciple.MemHenselizationIsPresented.{u} k Ω := by
  intro κ B hB z hz
  obtain ⟨U, z₀, h1, h2, h3, h4⟩ := RelativeHenselization.exists_finset_of_mem_localHenselizationOver κ B hB z hz
  refine ⟨U, z₀, h1, h2, h3, ?_⟩
  intro A hU hz₀ hκA hκ _ _
  exact h4 A hU hz₀ hκA hκ

end Desingularization.LogResolution.AdditiveWords
