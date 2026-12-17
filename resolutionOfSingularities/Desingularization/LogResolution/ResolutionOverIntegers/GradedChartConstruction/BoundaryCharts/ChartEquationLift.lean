import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct

universe u

namespace ProdOneAddPowSpan

theorem mul_mem_span_range {R : Type u} [CommRing R] {ι : Type} [Fintype ι] (M : R) (f : ι → R)
    {x : R} (hx : x ∈ Ideal.span (Set.range f)) :
    M * x ∈ Ideal.span (Set.range fun i => M * f i) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hx
  refine (Submodule.mem_span_range_iff_exists_fun R).2 ⟨c, ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem prod_one_add_pow_sub_one_mem_span {R : Type u} [CommRing R] {ι : Type} [Fintype ι] (e : ι → R) (k : ι → ℕ) :
    (∏ i, (1 + e i) ^ k i) - 1 ∈ Ideal.span (Set.range e) := by
  rw [← Ideal.Quotient.eq, map_prod, map_one]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_pow, map_add, map_one,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i)),
    add_zero, one_pow]

end ProdOneAddPowSpan

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct
