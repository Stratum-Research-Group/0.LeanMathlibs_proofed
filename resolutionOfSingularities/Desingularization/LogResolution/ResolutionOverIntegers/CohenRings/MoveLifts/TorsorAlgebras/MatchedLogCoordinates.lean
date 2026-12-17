import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GoodCharts
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GoodCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}

theorem matchedCoords_eq_logCoords_of_mem_nonUnitsIn {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} (CD : TiltChart TD ek)
    (hxs : ∀ i ∈ CD.zc.C.xs, ((CD.zc.xA i : CD.zc.A) : KV) ∈ nonUnitsIn CD.R0) :
    CD.P.J = CD.zc.C.xs := by
  refine Finset.Subset.antisymm CD.P.hJ (fun i hi => ?_)
  by_contra hJi
  obtain ⟨u, hu, hue⟩ := CD.P.unitJ i hi hJi
  obtain ⟨R, hRs, -, hnon⟩ := CD.overR
  have h := hnon _ (hxs i hi)
  have hU := isUnitIn_of_isUnit hRs hu
  rw [hue] at hU
  exact h.2 hU

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GoodCharts
