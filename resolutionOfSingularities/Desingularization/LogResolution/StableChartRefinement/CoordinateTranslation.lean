import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FormalFlow
import Desingularization.LogResolution.StableChartRefinement.TranslationFromCoordinates
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LargeHahnField

theorem existsTranslationOfCoordinateTranslation (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    ExistsTranslationOfCoordinateTranslation k Ω := by
  intro _ _ K Ax
  obtain ⟨p, hp, hc, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  let σ : Desingularization.LogResolution.FormalFlows.TaylorTranslationChart.RegularLogChart K := ⟨Ax.σ.r, Ax.σ.c, Ax.σ.s, Ax.σ.x, Ax.σ.y, Ax.σ.W, Ax.σ.R,
    Ax.σ.aff, Ax.σ.x_mem, Ax.σ.y_mem, Ax.σ.W_mem, Ax.σ.max_eq, Ax.σ.res_pb, Ax.σ.res_pind,
    Ax.σ.pb⟩
  obtain ⟨A, h1, h2, h3⟩ := Desingularization.LogResolution.FormalFlows.existsTranslationOfChartTranslation_of_charP p hk K
    ⟨σ, Ax.l, Ax.τ, Ax.id0, Ax.translation_coordinate, Ax.cap, Ax.cap_pos, Ax.cap_lt⟩
  refine ⟨ofFormalFlow A, h1, h2, fun κ ⟨B, hB, hR⟩ => ⟨B, hB, ?_⟩⟩
  change (A.Sg : Set Ω) = _
  rw [h3]
  exact hR

end Desingularization.LogResolution.PushedBall
