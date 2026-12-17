import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable (p : ℕ) [Fact p.Prime]

structure GradedChartAtPoint (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (V : PointSpace k K') (R : Subalgebra k K')
    extends GradedChartAt p F₀ X' V R where
  hΦ0 : ∀ sB, B.L.Φ sB ∈ 𝒜 0
  mono : IsMonomialBaseLift B
  xsR : ∀ i ∈ c.C.xs, ((c.σ (c.C.coord i) : c.A) : K') ∈ nonUnitsIn R
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
