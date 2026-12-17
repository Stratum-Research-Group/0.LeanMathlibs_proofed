import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinateCompatibility
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace ProductChartGenerators

theorem map_mem_productChart {kb Kb KY : Type u} [Field kb] [Field Kb] [Field KY] [Algebra kb Kb] [Algebra kb KY]
    (ib : Kb →ₐ[kb] KY) (Rb : Subalgebra kb Kb) {N1 : ℕ} (β : Fin N1 → KY) (h : KY) {x : Kb} (hx : x ∈ Rb) :
    ib x ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))

theorem generator_mem_productChart {kb Kb KY : Type u} [Field kb] [Field Kb] [Field KY] [Algebra kb Kb] [Algebra kb KY]
    (ib : Kb →ₐ[kb] KY) (Rb : Subalgebra kb Kb) {N1 : ℕ} (β : Fin N1 → KY) (h : KY) (b : Fin N1) :
    β b ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩))

end ProductChartGenerators

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem coordinatesMemProductChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.CoordinatesMemProductChart Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L KY _ _ ib N1 β G h θ _ a
  rcases a with k | i | j
  · show ib (TD.tiltCoord k) ∈ _
    rw [← (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek L.doubleChart).1 k]
    exact ProductChartGenerators.map_mem_productChart ib _ β _ (L.doubleChart.xbD _).2
  · exact (θ i).2
  · show L.productCoord ib β G j ∈ _
    induction j using Fin.addCases with
    | left k =>
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.productCoord, Fin.append_left]
      exact ProductChartGenerators.map_mem_productChart ib _ β _ (L.doubleChart.xbD _).2
    | right b =>
      simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.productCoord, Fin.append_right]
      exact Subalgebra.sum_mem _ fun b' _ =>
        mul_mem (ProductChartGenerators.map_mem_productChart ib _ β _ (G b b').2) (ProductChartGenerators.generator_mem_productChart ib _ β _ b')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
