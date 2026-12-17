import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.GradedQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.ChartQuotientEquiv
section

open DirectSum

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'}
  {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K'} {R : Subalgebra k K'} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartAt p F₀ X' V R)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.chartQuotientEquiv : D.c.S ⧸ Ideal.span {D.c.C.equation p} ≃+* D.c.A :=
  (Ideal.quotEquivOfEq D.c.ker.symm).trans (RingHom.quotientKerEquivOfSurjective D.c.surj)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.chartQuotientEquiv_mk (s : D.c.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.chartQuotientEquiv D (Ideal.Quotient.mk _ s) = D.c.σ s := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.QuotientMaps.ChartQuotientEquiv
