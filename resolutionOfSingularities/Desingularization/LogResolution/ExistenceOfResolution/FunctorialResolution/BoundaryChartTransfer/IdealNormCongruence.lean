import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.PointRingValues
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltIdealNormGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.IdealNormCongruence
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage_le_of_isClopen {p : ℕ} [Fact p.Prime] {Y : Scheme.{u}} (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) [IsOpenImmersion χB.c]
    (hdom : IsDomain (χB.S ⧸ Ideal.span {χB.C.equation p})) (UB : Y.Opens) (hclo : IsClopen (UB : Set Y)) (y : Y)
    (hyO : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB) (hyU : y ∈ UB) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.chartImage χB ≤ UB := by
  have : IrreducibleSpace (Spec (CommRingCat.of (χB.S ⧸ Ideal.span {χB.C.equation p}))) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum _))
  have hpc : _root_.IsPreconnected (χB.c.base '' Set.univ) :=
    (IsIrreducible.isConnected (IrreducibleSpace.isIrreducible_univ _)).isPreconnected.image _
      χB.c.base.hom.continuous.continuousOn
  have hsub := hpc.subset_isClopen hclo ⟨y, hyO, hyU⟩
  intro x hx
  exact hsub hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.untiltIdealNorm_congr {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
    {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {J J' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} (he : ∀ R ∈ W, J R = J' R) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm W J P = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm W J' P := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm
  refine congrArg sSup (Set.ext fun t => ⟨?_, ?_⟩)
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, he R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (he R hR).symm ▸ hf, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryChartTransfer.IdealNormCongruence
