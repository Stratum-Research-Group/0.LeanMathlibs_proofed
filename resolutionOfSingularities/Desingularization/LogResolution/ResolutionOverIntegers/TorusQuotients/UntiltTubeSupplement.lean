import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTubeSupplement
open scoped BigOperators
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K} {w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K} (h : P.LiesOver w) {R : Subalgebra k K} :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R ↔ w.IsCentredAt R := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm.IsCentredAt
  simp only [h.1, h.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.untiltIdealNorm_eq_idealNorm {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K} {w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K} (h : P.LiesOver w) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm W J P = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm W J w := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt h, h.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.mem_boundaryTube_of_mem_untiltTube {j : ℕ} {F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K j} {A : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K} {w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K} (h : P.LiesOver w)
    (hP : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube (V := V) F A) : w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube F A := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube, Set.mem_setOf_eq] at hP
  obtain ⟨h1, h2, ⟨R, hR, hc⟩, h4⟩ := hP
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety.tube, Set.mem_setOf_eq]
  refine ⟨⟨?_, ?_, R, hR, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt h).1 hc⟩, ?_⟩
  · rw [h.1]; exact h1
  · rw [h.1]; exact h2
  · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.untiltIdealNorm_eq_idealNorm h]; exact h4
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTubeSupplement
