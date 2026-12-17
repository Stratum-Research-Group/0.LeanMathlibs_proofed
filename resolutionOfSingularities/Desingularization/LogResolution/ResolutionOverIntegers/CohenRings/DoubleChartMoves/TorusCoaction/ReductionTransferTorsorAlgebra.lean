import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ChartTransferPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ReductionTorsorCoordinates

variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {nt : ℕ} {t : Fin nt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.cast_mem_of_mem_logCoords (L : LinkedChart TD ek F₀ N X' V) {i : Fin L.tauData.c.n} (hi : i ∈ L.tauData.c.C.xs) :
    Fin.cast L.hn i ∈ L.doubleChart.P.J := by
  rw [L.hJ]
  exact (L.hxs i).mp hi

section
variable (L : LinkedChart TD ek F₀ N X' V) (pr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorsorCoordRing p L.tauData.c.C L.doubleChart.P.numUnmatched →+* TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched)
  (ε : TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched ≃+* L.CoordAlgebra) (hpr : IsStandardProjection p L.tauData.c.C L.doubleChart.P.numUnmatched pr) (htr : L.IsChartTransport ε)
include hpr htr

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.map_ofChartRing (s : L.tauData.c.S) :
    ε (pr (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ofChartRing (p := p) (r' := L.doubleChart.P.numUnmatched) L.tauData.c.C s)) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ofChartRing p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.eS s) := by
  rw [hpr.1, htr.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.map_torsorCoord_inl (i : Fin L.tauData.c.n) (hi : i ∈ L.tauData.c.C.xs) :
    ε (pr (torsorCoordVar p L.tauData.c.C L.doubleChart.P.numUnmatched (Sum.inl i))) =
      torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (Sum.inl ⟨Fin.cast L.hn i, cast_mem_of_mem_logCoords L hi⟩) := by
  rw [hpr.2.1 i hi, htr.2.1 i hi (cast_mem_of_mem_logCoords L hi)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.map_torsorCoord_inr (e : Fin L.doubleChart.P.numUnmatched) :
    ε (pr (torsorCoordVar p L.tauData.c.C L.doubleChart.P.numUnmatched (Sum.inr e))) = torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (Sum.inr e) := by
  rw [hpr.2.2.1, htr.2.2]
end

end ReductionTorsorCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.reductionTransferToTorsorAlgebra {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] :
    ReductionTransferToTorsorAlgebra Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L pr ε hpr htr j' ξ ξe ϖ ρ h
  refine ⟨fun s => ?_, fun i hi => ?_, fun e => ?_⟩
  · show ρ (ε (pr (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ofChartRing (p := p) (r' := L.doubleChart.P.numUnmatched) L.tauData.c.C s))) = _
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.map_ofChartRing L pr ε hpr htr s]
    exact h.1 (L.eS s)
  · obtain ⟨l', hl, hρ⟩ := h.2.1 ⟨Fin.cast L.hn i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.cast_mem_of_mem_logCoords L hi⟩
    refine ⟨l', ?_, ?_⟩
    · show l' * WittVector.constantCoeff (j' (L.eS (L.tauData.c.C.coord i))) = ξ (Fin.cast L.hn i)
      rw [L.ht]
      exact hl
    · show ρ (ε (pr (torsorCoordVar p L.tauData.c.C L.doubleChart.P.numUnmatched (Sum.inl i)))) = _
      rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.map_torsorCoord_inl L pr ε hpr htr i hi]
      exact hρ
  · show ρ (ε (pr (torsorCoordVar p L.tauData.c.C L.doubleChart.P.numUnmatched (Sum.inr e)))) = _
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.map_torsorCoord_inr L pr ε hpr htr e]
    exact h.2.2 e

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.reductionTransferFromTorsorAlgebra {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] :
    ReductionTransferFromTorsorAlgebra Vp Λ kb := by
  intro red nt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L pr ε τ prh hpr htr hτ jQ ξ ξe ϖ ρB h
  have key : ∀ g, (ρB.comp τ.tau) (ε (pr g)) = ((ρB.comp prh).comp L.tauData.τL.tau) g := by
    intro g
    simp only [RingHom.comp_apply, hτ]
  refine ⟨fun s' => ?_, fun i => ?_, fun e => ?_⟩
  · have e1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.map_ofChartRing L pr ε hpr htr (L.eS.symm s')
    rw [RingEquiv.apply_symm_apply] at e1
    rw [← e1, key]
    exact h.1 (L.eS.symm s')
  · obtain ⟨i, hiJ⟩ := i
    obtain ⟨i0, rfl⟩ : ∃ i0 : Fin L.tauData.c.n, Fin.cast L.hn i0 = i :=
      ⟨Fin.cast L.hn.symm i, Fin.ext rfl⟩
    have hi0 : i0 ∈ L.tauData.c.C.xs := (L.hxs i0).mpr (by rw [← L.hJ]; exact hiJ)
    obtain ⟨l', hl, hρ⟩ := h.2.1 i0 hi0
    refine ⟨l', ?_, ?_⟩
    · have ht : L.eS.symm (L.doubleChart.zc.C.coord (Fin.cast L.hn i0)) = L.tauData.c.C.coord i0 := by
        rw [L.eS.symm_apply_eq, L.ht]
      show l' * WittVector.constantCoeff (jQ (L.eS.symm (L.doubleChart.zc.C.coord (Fin.cast L.hn i0)))) = ξ (Fin.cast L.hn i0)
      rw [ht]
      exact hl
    · exact (congrArg (ρB.comp τ.tau) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.map_torsorCoord_inl L pr ε hpr htr i0 hi0)).symm.trans ((key _).trans hρ)
  · exact (congrArg (ρB.comp τ.tau) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.ReductionTorsorCoordinates.map_torsorCoord_inr L pr ε hpr htr e)).symm.trans ((key _).trans (h.2.2 e))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
