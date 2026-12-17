import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.AdjoinedPrime
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialSpans
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PolynomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialSpansSupplement
open scoped BigOperators
section
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial_mem_piece (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K' l)
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hv : ∀ i, v i ∈ G.pc (Pi.single i 1))
    (z : (Fin c.n → ℤ) × (Fin l → ℤ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial c v z ∈ G.pc (∑ j, z.2 j • (Pi.single j 1 : Fin l → ℤ)) := by
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.prod_mem_piece G Finset.univ (fun i => (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.chartCoord (K' := K') c i) ^ z.1 i) (fun _ => (0 : Fin l → ℤ))
    (fun i _ => by
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.zpow_mem_piece G (hK ((c.σ (c.C.coord i) : c.A) : K)) (z.1 i)
      rwa [smul_zero] at h)
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.prod_mem_piece G Finset.univ (fun j => v j ^ z.2 j) (fun j => z.2 j • (Pi.single j 1 : Fin l → ℤ))
    (fun j _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.zpow_mem_piece G (hv j) (z.2 j))
  have h3 := G.mul _ _ _ _ h1 h2
  rw [Finset.sum_const_zero, zero_add] at h3
  exact h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isHomogeneous_laurentMonomial (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K' l)
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hv : ∀ i, v i ∈ G.pc (Pi.single i 1))
    (z : (Fin c.n → ℤ) × (Fin l → ℤ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsHomogeneous G (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial c v z) := ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial_mem_piece c v G hK hv z⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isHomogeneous_of_isLaurentMonomial (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K' l)
    (hK : ∀ f : K, algebraMap K K' f ∈ G.pc 0) (hv : ∀ i, v i ∈ G.pc (Pi.single i 1)) {χ : K'}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c v χ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsHomogeneous G χ := by
  obtain ⟨z, -, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_iff c v χ).1 h
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isHomogeneous_laurentMonomial c v G hK hv z

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialSpansSupplement
