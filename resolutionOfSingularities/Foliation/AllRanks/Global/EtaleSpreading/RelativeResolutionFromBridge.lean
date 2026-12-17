import Foliation.AllRanks.Global.EtaleSpreading.RelativeResolutionStatements

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {s : ℕ} (AX : Fin s → Subalgebra k K)
  (π : IdealSheaf k K)

theorem relativeResolutionExists_of_bridge (hB : ExistsValidRelativeResolutionData K F AX π) (hR : RelativeUniformization.{u}) : RelativeResolutionExists K F AX π := by
  intro hset hc hs hinv nd rk htr hrk S
  obtain ⟨ups, n', hn', hu, Ω, i1, i2, i3, ρ, hV, hL, hVG⟩ := hB hset hc hs hinv nd rk htr hrk S
  have : CharZero k := hset.2.1
  refine ⟨ups, n', hn', hu, Ω, i1, i2, i3, ρ, hV, hL, ?_⟩
  obtain ⟨W₁, hW₁, Mon', Pos', Div', h1, h2, h3, hv, hconv, C, hrat, hgg, y₁, hy₁, hcen, hi, hii, hii', hiii, hv'⟩ :=
    hR nd rk k Ω E (resolutionDataOfSituation S n' ρ) hV s AX hc hs π hset.2.2.2.2.2.2.1 S.model S.β S.isFrame S.chartRing S.valuationPoint S.valuationPoint_mem hL S.fπ S.hfπ
      S.pull_eq_span_generator hVG
  exact ⟨W₁, Mon', Pos', Div', C, y₁, isFrameBlowupModel_of_gradedVarietyWithBoundary S.isFrame.2.1 S.isFrame.2.2.1 hW₁, h1, h2, h3, hv, hconv, hrat,
    hgg, hy₁, hcen, hi, hii, hii', hiii, hv'⟩

end Foliation.AllRanks.Global.EtaleSpreading
