import Desingularization.SemistableReduction.LogChartAlgebra.NonUnitMonomialsInRadical
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace StratumMonomials

theorem nonUnitMonomialsInRadical_of_unitTimesMonomial (k : Type u) [Field k] (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) : NonUnitMonomialsInRadical k := by
  intro K _ _ π R hR C m hm
  obtain ⟨a, ha, hU⟩ := hMonomialDivisorUnit K π R hR C m hm.2
  have h0 : a ≠ 0 := by
    rintro rfl
    apply hm.1.2
    rw [FaceProjection.laurentMonomial_zero, div_one] at hU
    exact hU
  refine ⟨hm.1.1, 1, ?_⟩
  rw [pow_one]
  have hx : (⟨m / laurentMonomial C.e a, hU.1⟩ : R) • laurentMonomial C.e a = m := by
    rw [Subalgebra.smul_def]
    exact div_mul_cancel₀ m (FaceProjection.laurentMonomial_ne_zero C.e a)
  rw [← hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, h0, rfl⟩)

theorem noFreeParametersOnStratum_of_nonUnitMonomials (k : Type u) [Field k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : ExistsLogChartNearPoint k)
    (hNonUnitMonomialsInRadical : NonUnitMonomialsInRadical k) : NoFreeParametersOnStratum k := by
  intro K _ _ π R hR C hsub
  by_contra hc
  have i : Fin C.c := ⟨0, Nat.pos_of_ne_zero hc⟩
  obtain ⟨R', hRR', hloc, hyU, hmono⟩ := exists_generization_isUnit_and_monomials_nonUnit hB hG π R hR C i
  obtain ⟨-, n, hn⟩ := hsub (EtaleLogCharts.y_mem_nonunits C i)
  have hS : Desingularization.LogRegularModels.nonUnits R ∩ Desingularization.LogRegularModels.monomials π R ⊆ Desingularization.LogRegularModels.nonUnits R' := by
    intro m hm
    obtain ⟨-, j, hj⟩ := hNonUnitMonomialsInRadical K π R hR C hm
    refine mem_nonUnits_of_pow_mem (hRR' hm.1.1) (spanIn_subset_nonUnits hB hloc hRR' ?_ hj)
    rintro _ ⟨a, ha, h0, rfl⟩
    exact hmono a ha h0
  exact (spanIn_subset_nonUnits hB hloc hRR' hS hn).2 (isUnit_pow hyU n)

end StratumMonomials

theorem noFreeParametersOnStratum_of_unitTimesMonomial (k : Type u) [Field k] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hG : ExistsLogChartNearPoint k)
    (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) : NoFreeParametersOnStratum k :=
  StratumMonomials.noFreeParametersOnStratum_of_nonUnitMonomials k hB hG (StratumMonomials.nonUnitMonomialsInRadical_of_unitTimesMonomial k hMonomialDivisorUnit)

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
