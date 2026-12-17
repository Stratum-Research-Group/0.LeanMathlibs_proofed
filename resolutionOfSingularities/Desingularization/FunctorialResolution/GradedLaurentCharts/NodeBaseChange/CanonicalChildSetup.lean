import Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeSubalgebraFlat
import Desingularization.FunctorialResolution.GradedLaurentCharts.CanonicalSquareNorms
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionPreserved
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalWeightZero
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildChart
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
import Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlat
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildSetup
universe u

section

open AddMonoidAlgebra

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ChildOverlapSetup {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}
    (φ₁ φ₂ : K →+* K') (B : Set K') (D : Fin r) (X X' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (a₁ a₂ : K) (μ μ' : Fin r → ℤ)
    (Cb Cb' : Subalgebra k K') : Prop :=
  ∃ Qv Qv' : K',
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X)
      (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X')))
      (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X')) Qv ∧
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X')
      (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X')))
      (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X')) Qv' ∧
    single μ (φ₁ a₁) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₂ a₂) μ' ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') ∧
    single μ' (φ₂ a₂) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ a₁) μ ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') ∧
    (∃ x' : K', (single 0 x' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') ∧
      ∃ s ∈ Algebra.adjoin k ((Cb : Set K') ∪ Cb'), Qv⁻¹ = x' * s) ∧
    (∃ x : K', (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X) ∧
      ∃ s ∈ Algebra.adjoin k ((Cb : Set K') ∪ Cb'), Qv'⁻¹ = x * s)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildSetup
