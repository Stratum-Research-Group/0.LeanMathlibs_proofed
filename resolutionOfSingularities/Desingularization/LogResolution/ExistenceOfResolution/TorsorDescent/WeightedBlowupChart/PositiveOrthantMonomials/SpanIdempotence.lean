import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CharacteristicZeroCase
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedChartExistence
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.FiniteGenerationOfChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.GradedChartDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.SpanIdempotence
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.spanIn_singleton_mul_of_isUnitIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {R : Subalgebra k K} {u x : K} (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R u) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {u * x} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} := by
  have hU : IsUnit (⟨u, hu.1⟩ : R) := (hB.isU_iff _).1 hu
  have e : u * x = (⟨u, hu.1⟩ : R) • x := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  rw [e, Submodule.span_singleton_smul_eq hU]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.spanIn_idem {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  rw [Submodule.span_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.le_normalization {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) :
    A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A)))

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.SpanIdempotence
