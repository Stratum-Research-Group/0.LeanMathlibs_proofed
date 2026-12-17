import Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeSubalgebraFlat
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionPreserved
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildDivisorIdeal
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalGradedImages
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalZeroPartBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildIteratedInversion
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildGenerators
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_generatorSets_of_lt (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) {i : ℕ}
    (h : i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).numGeneratorSets) (hi : i < N.numGeneratorSets) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).generatorSets ⟨i, h⟩ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) (F.getD l (1, 0)).1 (F.getD l (1, 0)).2
        (N.generatorSets ⟨i, hi⟩)) := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode, Fin.snoc, hi]
  rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_generatorSets_last (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) {i : ℕ}
    (h : i < (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).numGeneratorSets) (hi : ¬ i < N.numGeneratorSets) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).generatorSets ⟨i, h⟩ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
      {AddMonoidAlgebra.single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1} := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode, Fin.snoc, hi]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_divisorGenerators_self (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
      (N.piCoefficient * (F.getD l (1, 0)).1) (N.piExponent + (F.getD l (1, 0)).2) := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_divisorGenerators_of_ne (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r) (F : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) {D₀ : Fin r}
    (hD₀ : D₀ ≠ D) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode N D F l).divisorGenerators D₀ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) (F.getD l (1, 0)).1 (F.getD l (1, 0)).2
        (N.divisorGenerators D₀)) := by
  simp [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.childChartNode, hD₀]

variable {A' : Type u} [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.child_side_conditions (φ : FractionRing A →+* FractionRing A') (B : Set (FractionRing A')) {Dset : Finset (Fin r)}
    {D : Fin r} (hD : D ∈ Dset) (N : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant N.chart N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators)
    {F : List (FractionRing A × (Fin r → ℤ))} (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F) {l : ℕ} (hl : l < F.length)
    (hfl : ∃ ψ : N.chart →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B N.chart, (∀ x : N.chart, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) =
      AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff)) ∧ ψ.Flat) :
    (F.getD l (1, 0)).1 ≠ 0 ∧ single (F.getD l (1, 0)).2 (F.getD l (1, 0)).1 ∈ N.chart ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2) ∧
      N.chart ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 ≤
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 ∧
      (∀ f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam →
        f ≠ 0 → ∀ D' ∉ Dset, lam D' = 0) ∧
      (∀ G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r), G ⊆ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 →
        ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2), ∀ M : ℕ,
          z * (single (F.getD l (1, 0)).2 (φ (F.getD l (1, 0)).1) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) ^ M ∈
            Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' G) →
          z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2))
            (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2)
              (F.getD l (1, 0)).1 (F.getD l (1, 0)).2 G)) := by
  have hf := hF.2.1 _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.getD_mem_of_lt F (1, 0) hl)
  have H := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowup_preserves_iteratedInversionInvariant k (FractionRing A) r N.chart N.numGeneratorSets N.generatorSets N.piCoefficient N.piExponent N.weightTwoCoefficients Dset N.divisorGenerators D hD hI _ _ hf.1 hf.2.fst
    hf.2.snd
  have hRX := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.le_traceBlowupChart D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2
  have hXl := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.traceBlowupChart_le_adjoin_monomialInverse D N.chart (F.getD l (1, 0)).1 (F.getD l (1, 0)).2
  refine ⟨hf.1, hf.2.fst, H.1.1, hRX, hXl, H.1.2.2.2.2.2.2.2.2.2.2.1, fun G hG => ?_⟩
  obtain ⟨ψ, hψ⟩ := hfl
  have hb := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChange_flat_of_monomial_localization k (FractionRing A) (FractionRing A') r N.chart _ φ B _ _ hf.1 hf.2.fst hRX hXl ψ hψ.1 hψ.2
  obtain ⟨ψX, hψX⟩ := hb
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.saturation_of_flat_baseChange (hRX hf.2.fst) hG ψX hψX.1 hψX.2

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildGenerators
