import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartProductData
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

def ExistsGradedExpansionDataOfKerLe (k : Type u) [CommRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) {mt : ℕ}
  (t : Fin mt → k) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
  (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : PerfectCompleteValuation p O), ExistsWittBase p red t → 1 ≤ N → MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ →
  ∀ (R : Subalgebra k K') (D : NaturalChartAtPoint p F₀ N X' V R), IsMonomialBaseLift D.B →
    (∀ i ∈ D.c.C.xs, ((D.c.xA i : D.c.A) : K') ∈ nonUnitsIn R) → IsRigidAt Vp D.B N → KerLeKerReduction red D.c →
    ∀ r' : ℕ, ∃ DT : GradedLocalExpansionDataAt p F₀ N X' V Vp r' R, DT.toNaturalChartAtPoint = D

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
