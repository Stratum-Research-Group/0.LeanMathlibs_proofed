import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.CoordinateMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightFiltration
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators (mem_weightZeroPart_iff hasWeight_congr hasWeight_mul hasWeight_sub hasWeight_zpow zpow_mem_of_isUnitIn exists_homogeneous_coeffs_of_mem_spanIn smul_eq_coe_mul)
universe u


section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

theorem span_remainderTerms_le_sup_succ (ht : Transcendental K' T) (hinv : IsWeightInvariant (K' := K') T E) (D : ℕ) (l : ℤ) :
    Submodule.span (weightZeroPart (K' := K') E) (remainderTerms H D l) ≤
      Submodule.span (weightZeroPart (K' := K') E) (monomialGeneratorsOfWeight H l) ⊔ Submodule.span (weightZeroPart (K' := K') E) (remainderTerms H (D + 1) l) := by
  rw [Submodule.span_le]
  rintro g ⟨α, hα, e, heE, hew, rfl⟩
  have hT := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental ht
  obtain ⟨a0, ha0, hm, hdiv⟩ := H.res (l - coordinateMonomialWeight H α) e heE hew
  have ha0' := (mem_weightZeroPart_iff (T := T)).1 ha0
  have hmE : e - a0 * H.ν ^ ((l - coordinateMonomialWeight H α) / (H.w : ℤ)) ∈ E :=
    E.sub_mem heE (E.mul_mem ha0'.1 (zpow_mem_of_isUnitIn H.ν_unit _))
  have hmw : HasWeight (K' := K') T (l - coordinateMonomialWeight H α) (e - a0 * H.ν ^ ((l - coordinateMonomialWeight H α) / (H.w : ℤ))) := by
    by_cases hw : (H.w : ℤ) ∣ (l - coordinateMonomialWeight H α)
    · refine hasWeight_sub hew (hasWeight_congr ?_ (hasWeight_mul hT ha0'.2 (hasWeight_zpow H.ν_wt _)))
      rw [zero_add, Int.ediv_mul_cancel hw]
    · rw [hdiv hw, zero_mul, sub_zero]; exact hew
  obtain ⟨ee, hee, hsum⟩ := exists_homogeneous_coeffs_of_mem_spanIn ht hinv (coordinates H) (coordinateWeight H) (coordinates_mem H) (hasWeight_coordinates H) hmE hmw
    (by unfold spanIn; rw [range_coordinates]; exact hm)
  have heq : coordinateMonomial H α * e = (H.ν ^ ((l - coordinateMonomialWeight H α) / (H.w : ℤ)) * coordinateMonomial H α) * a0 +
      ∑ i, coordinateMonomial H (α + Pi.single i 1) * ee i := by
    have he : e = a0 * H.ν ^ ((l - coordinateMonomialWeight H α) / (H.w : ℤ)) + ∑ i, coordinates H i * ee i := by rw [← hsum]; ring
    rw [he, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by rw [coordinateMonomial_add_single]; ring
  rw [heq]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · by_cases hw : (H.w : ℤ) ∣ (l - coordinateMonomialWeight H α)
    · have hN : H.ν ^ ((l - coordinateMonomialWeight H α) / (H.w : ℤ)) * coordinateMonomial H α ∈ monomialGeneratorsOfWeight H l := by
        refine ⟨exponentOfMonomial H α ((l - coordinateMonomialWeight H α) / (H.w : ℤ)), exponentOfMonomial_mem_extendedMonoid H α _, ?_, ?_⟩
        · rw [exponentWeight_exponentOfMonomial, Int.ediv_mul_cancel hw]; ring
        · rw [character_exponentOfMonomial, mul_comm]
      have := Submodule.smul_mem (Submodule.span (weightZeroPart (K' := K') E) (monomialGeneratorsOfWeight H l)) (⟨a0, ha0⟩ : weightZeroPart (K' := K') E)
        (Submodule.subset_span hN)
      rwa [smul_eq_coe_mul, mul_comm] at this
    · rw [hdiv hw, mul_zero]; exact zero_mem _
  · refine Submodule.sum_mem _ fun i _ => Submodule.subset_span
      ⟨α + Pi.single i 1, by rw [sum_add_single, hα], ee i, (hee i).1, ?_, rfl⟩
    refine hasWeight_congr ?_ (hee i).2
    rw [coordinateMonomialWeight_add_single]; ring

theorem mem_span_monomialGenerators_sup_remainderTerms (ht : Transcendental K' T) (hinv : IsWeightInvariant (K' := K') T E) (D : ℕ) (l : ℤ) {g : K''} (hg : g ∈ E)
    (hgw : HasWeight (K' := K') T l g) :
    g ∈ Submodule.span (weightZeroPart (K' := K') E) (monomialGeneratorsOfWeight H l) ⊔ Submodule.span (weightZeroPart (K' := K') E) (remainderTerms H D l) := by
  induction D with
  | zero =>
    refine Submodule.mem_sup_right (Submodule.subset_span ⟨0, by simp, g, hg, ?_, by simp [coordinateMonomial]⟩)
    simpa [coordinateMonomialWeight] using hgw
  | succ D ih =>
    exact (sup_le le_sup_left (span_remainderTerms_le_sup_succ H ht hinv D l)) ih

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
