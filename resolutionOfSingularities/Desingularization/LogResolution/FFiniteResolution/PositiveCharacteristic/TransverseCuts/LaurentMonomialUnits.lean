import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.DerivationsOfSquares
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_eq_prod_pow_of_nonneg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (ha : ∀ i, 0 ≤ a i) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial e a = ∏ i, (e i : K) ^ (a i).toNat := by
  simp only [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg (ha i)]

theorem exists_isUnitIn_div_prod_pow_of_subset_radicalIn (hMonomialDivEqUnitMulMonomial : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) {R : Subalgebra k K} {πR : Set K}
    (C : LogCoordinates R πR) (hR : IsPoint R) (hC : IsSimpleNormalCrossings C) (m : K) (hm : m ∈ R) (h0 : m ≠ 0) (hπ : πR ⊆ radicalIn R {m}) :
    ∃ a : Fin C.r → ℕ, IsUnitIn R (m / ∏ i, (C.e i : K) ^ a i) := by
  obtain ⟨a, ha, hu⟩ := hMonomialDivEqUnitMulMonomial K (fun _ => πR) R hR C m ⟨hm, h0, hπ⟩
  refine ⟨fun i => (a i).toNat, ?_⟩
  rw [← laurentMonomial_eq_prod_pow_of_nonneg _ _ ((hC a).1 ha)]
  exact hu

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
