import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BasicOpenRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ToricBlowupCharts
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ToricBlowupChartsSupplement
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

variable {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_var (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (j : Fin l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c v (v j) := by
  classical
  refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_iff c v _).2 ⟨(0, Pi.single j 1), fun _ _ => rfl, ?_⟩
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial, Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]
  rw [Finset.prod_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, zpow_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_div (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') {χ χ' : K'} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c v χ)
    (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c v χ') (h0 : χ ≠ 0) (h0' : χ' ≠ 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c v (χ / χ') := by
  obtain ⟨z, hz, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_iff c v _).1 h
  obtain ⟨w, hw, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_iff c v _).1 h'
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_iff c v _).2 ⟨z - w, by rw [sub_eq_add_neg]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isSupportedOnLogCoords_add hz (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isSupportedOnLogCoords_neg hw),
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial_sub c v h0 h0').symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_of_mem_blowupChartMonomials (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (Γ : Finset K') {s : K'}
    (hΓ : ∀ γ ∈ Γ, γ ≠ 0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c v γ) (hs : s ∈ Γ) : ∀ χ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.blowupChartMonomials v Γ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c v χ := by
  classical
  intro χ hχ
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.blowupChartMonomials, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hχ
  rcases hχ with ⟨j, rfl⟩ | ⟨γ, hγ, rfl⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_var c v j
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_div c v (hΓ γ hγ).2 (hΓ s hs).2 (hΓ γ hγ).1 (hΓ s hs).1

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ToricBlowupChartsSupplement
