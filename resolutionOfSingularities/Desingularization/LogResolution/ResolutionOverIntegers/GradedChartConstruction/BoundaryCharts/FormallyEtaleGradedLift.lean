import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.HomogeneousAway
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation DirectSum

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V : PointSpace k K}
  {R : Subalgebra k K}

noncomputable def quotientEquiv (D : GradedChartAt p F V R) : D.c.S ⧸ Ideal.span {D.c.C.equation p} ≃+* D.c.A :=
  (Ideal.quotEquivOfEq D.c.ker.symm).trans (RingHom.quotientKerEquivOfSurjective D.c.surj)

theorem quotientEquiv_mk (D : GradedChartAt p F V R) (x : D.c.S) : quotientEquiv D (Ideal.Quotient.mk _ x) = D.c.σ x := rfl

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts
