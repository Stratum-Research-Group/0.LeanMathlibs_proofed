import Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeSubalgebraFlat
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionPreserved
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildSetupExists
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalZeroPartBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlat
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildFlatness
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.traceBlowupChart_le_adjoin_inverse {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ} (D : Fin r)
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (a : K) (μ : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R a μ ≤ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse a μ}) := by
  refine Algebra.adjoin_le (Set.union_subset (fun _ hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
  rintro _ ⟨x, -, rfl⟩
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl x.2)) (Algebra.subset_adjoin (Or.inr rfl))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_baseChange_flat {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
    {A' : Type u} [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]
    (φ : FractionRing A →+* FractionRing A') (B : Set (FractionRing A'))
    {Dset : Finset (Fin r)} {D : Fin r} (hD : D ∈ Dset) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r)
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators)
    {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length)
    (hψ : ∃ ψ : N.chart →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B N.chart, (∀ x : N.chart, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff)) ∧ ψ.Flat) :
    ∃ ψ : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart,
      (∀ x : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff)) ∧ ψ.Flat := by
  obtain ⟨ψ, hψ, hfl⟩ := hψ
  have hfF := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl
  obtain ⟨ha, hfR, hfT⟩ := hF.2.1 _ hfF
  have H8 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators D hD hI _ _ ha hfR hfT
  have hXg := H8.1.1
  obtain ⟨hτ, hτR, hτR', -⟩ := hI.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD
  have hRX := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.le_traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2
  have hZ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart_inclusion_flat k (FractionRing A) r _ D (N.weightTwoCoefficients D) hXg hτ (hRX hτR) (hRX hτR') H8.2
  obtain ⟨ψX, hψX, hflX⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChange_flat_of_monomial_localization k (FractionRing A) (FractionRing A') r N.chart _ φ B _ _ ha hfR hRX
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.traceBlowupChart_le_adjoin_inverse D N.chart _ _) ψ hψ hfl
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart_baseChange_flat k _ _ r _ D φ B hXg hZ ψX hψX hflX

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildFlatness
