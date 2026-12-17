import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceChartFormula
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroOfTraceChartFormula_of_normalizedBlowup (h5 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotientFormulaGeneral.{u}) (h6 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariantImpliesNormal.{u}) (h8 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceBlowupPreservesIteratedInversionInvariant.{u}) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroOfTraceChartFormula.{u} := by
  intro k K _ _ _ r R s zG cπ nπ τ Dset dG D hD hI hF m c n hc hgen hspan
  have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hI.1
  have hw := hI.2.2.2.2.2.2.2.2.2.2.1
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 := hgen 0
  have H8 := h8 k K r R s zG cπ nπ τ Dset dG D hD hI (c 0) (n 0) (hc 0) h0.fst h0.snd
  have hRT : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R (c 0) (n 0) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have H6 := h6 k K r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceBlowupChart D R (c 0) (n 0)) (s + 1) _ _ _ τ Dset _ H8.1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.hasFullConstantField_mono hF hRT)
  have hnw : ∀ i, ∀ D' ∉ Dset, n i D' = 0 := fun i D' hD' =>
    hw _ (hgen i).fst (n i) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single _ _) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero (hc i)) D' hD'
  have hτ' : ∀ D', (fun D => if D ∈ Dset then τ D else 1) D' ≠ 0 := by
    intro D'
    by_cases hD' : D' ∈ Dset
    · simp only [if_pos hD']; exact (hu D' hD').1
    · simp only [if_neg hD']; exact one_ne_zero
  have hunits : ∀ D', (AddMonoidAlgebra.single (2 • Pi.single D' (1 : ℤ))
        ((fun D => if D ∈ Dset then τ D else 1) D') ∈ R ∧
      AddMonoidAlgebra.single (-(2 • Pi.single D' (1 : ℤ))) ((fun D => if D ∈ Dset then τ D else 1) D')⁻¹ ∈ R) ∨
      ∀ f ∈ R, ∀ n ∈ (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff.support, n D' = 0 := by
    intro D'
    by_cases hD' : D' ∈ Dset
    · left
      simp only [if_pos hD']
      exact ⟨(hu D' hD').2.1, (hu D' hD').2.2.1⟩
    · right
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.weight_apply_eq_zero_of_notMem hR hw hD'
  have H5 := h5 k K r R (fun D => if D ∈ Dset then τ D else 1) hR hτ' hunits m c n hc (fun i => (hgen i).fst)
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.adjoin_eq_traceBlowupChart D R m c n hgen hspan, H6] at H5
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.degreeZeroPart_zeroPart, H5]
  have hset : Set.range (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm (fun D => if D ∈ Dset then τ D else 1) (c i) (n i) *
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse ((c 0) ^ 2 * ∏ D' : Fin r, (fun D => if D ∈ Dset then τ D else 1) D' ^ (-(n 0 D'))) 0) =
      Set.range (fun i => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (c i) (n i) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse ((c 0) ^ 2 * ∏ D' : Fin r, τ D' ^ (-(n 0 D'))) 0) := by
    congr 1
    funext i
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.prod_ite_pow_neg_weight Dset τ (n i) (hnw i), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.prod_ite_pow_neg_weight Dset τ (n 0) (hnw 0)]
  rw [hset]

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceChartFormula
