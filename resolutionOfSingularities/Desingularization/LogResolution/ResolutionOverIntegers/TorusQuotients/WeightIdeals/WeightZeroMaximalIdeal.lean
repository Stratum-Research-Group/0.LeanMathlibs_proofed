import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAway
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'}

theorem finiteType_weightZeroPart [FaithfulSMul k K'] [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {c : K'}
    (hTS : InvariantChartSetting p T E r c f) : Algebra.FiniteType k (weightZeroPart (K' := K') E) := by
  obtain ⟨hch, -⟩ := gradedChartDecomposition_of_chartAxioms k hB K' K'' T E r c hTS.tr hTS.pos hTS.chart hTS.inv hTS.unit
  rw [← Subalgebra.fg_iff_finiteType]
  exact hch.1.map _

theorem away_le_away_mul {s t : K''} (hs : s ∈ E) (ht : t ∈ E) (hs0 : s ≠ 0) (ht0 : t ≠ 0) :
    away E s ≤ away E (s * t) := by
  refine Algebra.adjoin_le (Set.union_subset (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E _) ?_)
  rintro _ rfl
  have : s⁻¹ = t * (s * t)⁻¹ := by field_simp
  rw [this]
  exact Subalgebra.mul_mem _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E _ ht) (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.inv_mem_away E _)

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
