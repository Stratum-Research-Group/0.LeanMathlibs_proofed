import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ExposedFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialSpanOfSet
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialSpanOfSetSupplement
open scoped BigOperators
section
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.unitMonomial_mem_of_mem_spec {p : ℕ} {A R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) {q : Fin r → ℤ} (hq : q ∈ Q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.le_of_mem_spec hR (by
    have h := T.σmono ⟨q, hq⟩
    have hr : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ Set.range T.σ := ⟨_, h⟩
    rw [T.range] at hr
    exact hr)

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialSpanOfSetSupplement
