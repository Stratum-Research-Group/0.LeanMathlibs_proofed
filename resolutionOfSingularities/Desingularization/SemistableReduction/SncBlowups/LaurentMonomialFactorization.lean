import Desingularization.SemistableReduction.SncBlowups.DerivationSquareNonUnits
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_eq_prod_pow_of_nonneg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (ha : ∀ i, 0 ≤ a i) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a = ∏ i, (e i : K) ^ (a i).toNat := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (ha i)]

theorem exists_isUnitIn_div_prod_monomialBase_pow (hMonomialDivUnitMonomial : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k) {R : Subalgebra k K} {πR : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsPoint R) (hC : IsSncLogCoord C) (m : K) (hm : m ∈ R) (h0 : m ≠ 0) (hπ : πR ⊆ Desingularization.LogRegularModels.radical R {m}) :
    ∃ a : Fin C.r → ℕ, Desingularization.LogRegularModels.IsUnitIn R (m / ∏ i, (C.e i : K) ^ a i) := by
  obtain ⟨a, ha, hu⟩ := hMonomialDivUnitMonomial K (fun _ => πR) R hR C m ⟨hm, h0, hπ⟩
  refine ⟨fun i => (a i).toNat, ?_⟩
  rw [← laurentMonomial_eq_prod_pow_of_nonneg _ _ ((hC a).1 ha)]
  exact hu

end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
