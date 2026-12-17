import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.GradedChartLocalizationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PolynomialChartAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BasicOpenRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentMonomialsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PolynomialChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BasicOpenRestrictionSupplement
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen_subalgebra (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (f : c.A) (hf : (f : K) ≠ 0) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf).A = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A (f : K) := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A ((c.σ (Classical.choose (c.surj f)) : c.A) : K) = _
  rw [Classical.choose_spec (c.surj f)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen_logCoords (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (f : c.A) (hf : (f : K) ≠ 0) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf).C.xs = c.C.xs := by
  show c.C.xs \ ∅ = c.C.xs; exact Finset.sdiff_empty

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen_presentation_coord (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (f : c.A) (hf : (f : K) ≠ 0) (i : Fin c.n) :
    (((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf).σ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf).C.coord i) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf).A) : K) = ((c.σ (c.C.coord i) : c.A) : K) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LogCoordinateRemoval.localizationAwayChart_presentation_algebraMap c _ _ ∅ _ (c.C.coord i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.chartCoord_restrictBasicOpen (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (f : c.A) (hf : (f : K) ≠ 0) (i : Fin c.n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.chartCoord (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf) i = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.chartCoord (K' := K') c i := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.chartCoord; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen_presentation_coord]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial_restrictBasicOpen (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (f : c.A) (hf : (f : K) ≠ 0) {l : ℕ} (v : Fin l → K')
    (z : (Fin c.n → ℤ) × (Fin l → ℤ)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf) v z = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial c v z := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial
  show (∏ i : Fin c.n, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.chartCoord (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf) i ^ z.1 i) * _ = _
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.chartCoord_restrictBasicOpen]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_restrictBasicOpen_iff (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (f : c.A) (hf : (f : K) ≠ 0) {l : ℕ} (v : Fin l → K') (χ : K') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf) v χ ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsLaurentMonomial c v χ := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.isLaurentMonomial_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, fun i hi => hz i (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen_logCoords]; exact hi), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial_restrictBasicOpen c f hf v z⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, fun i hi => hz i (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen_logCoords] at hi; exact hi), (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.laurentMonomial_restrictBasicOpen c f hf v z).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.polynomialChart_restrictBasicOpen (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (f : c.A) (hf : (f : K) ≠ 0) {l : ℕ} (v : Fin l → K') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen c f hf).A v = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) (algebraMap K K' (f : K)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.restrictBasicOpen_subalgebra]
  have hup : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mapToExtensionField (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A (f : K)) : Set K') ⊆
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v) (algebraMap K K' (f : K)) := by
    rintro _ ⟨x, hx, rfl⟩
    show algebraMap K K' x ∈ _
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.algebraMap_mem_polynomialChart c.A v ⟨x, hx⟩))
      · rw [Set.mem_singleton_iff] at hx; subst hx
        rw [map_inv₀]; exact Algebra.subset_adjoin (Or.inr rfl)
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply]; exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | ⟨i, rfl⟩)
    · exact hup hx
    · exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.var_mem_polynomialChart c.A v i))
  · apply Algebra.adjoin_le
    rintro x (hx | hx)
    · revert x
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart c.A v ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart.polynomialChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.adjoinInv c.A (f : K)) v
      apply Algebra.adjoin_le
      rintro x (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨a, Algebra.subset_adjoin (Or.inl ha), rfl⟩)
      · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.var_mem_polynomialChart _ v i
    · rw [Set.mem_singleton_iff] at hx; subst hx
      rw [← map_inv₀]
      exact Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inr rfl), rfl⟩)

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BasicOpenRestrictionSupplement
