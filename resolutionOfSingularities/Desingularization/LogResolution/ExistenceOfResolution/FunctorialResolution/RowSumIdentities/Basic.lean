import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmbientChartRefinement.AmbientLocalizations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LinearTermTransfer.SumsInImage
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RowSumIdentities.Basic
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RowSumIdentities.sum_mul_sub_eq {R : Type*} [CommRing R] {n : ℕ} (a ε M : Fin n → R) (v' Y₀ : R) :
    ∑ l, a l * (M l - v' * ε l * Y₀) = ∑ l, a l * M l - v' * (∑ l, a l * ε l) * Y₀ := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RowSumIdentities.sum_mul_sub_add_eq {R : Type*} {K : ℕ} (b m d c : Fin K → R) [CommRing R] (v' Y₀ : R) :
    ∑ k, (b k * (m k - v' * d k * Y₀) + c k) = ∑ k, (b k * m k + c k) - v' * Y₀ * ∑ k, b k * d k := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RowSumIdentities.Basic
