import Desingularization.Functorial.Commutation.CommutationOfTranslations
import Desingularization.Functorial.RestrictedCoordinates.RestrictedCoordinates
import Desingularization.Functorial.CoefficientStability.CoefficientStability
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.Functorial.TaylorExpansion

open MvPowerSeries Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.BigCellPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ} {ρ : LinearRepresentationData k r L} {α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K}

theorem big_cell_factorization (hA : IsRationalAction ρ α) (T : K)
    (hTu : α T = algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) T * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (MvPolynomial.X Coordinate.firstTorus)) :
    ((Desingularization.Functorial.BigCellPresentations.torusPart hA).T = 1 ∧ (∀ i, (Desingularization.Functorial.BigCellPresentations.torusPart hA).ε i = true) ∧ (Desingularization.Functorial.BigCellPresentations.torusPart hA).N = r + 2) ∧
    (∀ q ∈ Desingularization.Functorial.BigCellPresentations.blockParts hA ++ Desingularization.Functorial.BigCellPresentations.laterParts hA, q.T = 0 ∧ q.IsGroupLaw ∧ q.τ T = C T ∧ _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) (Desingularization.Functorial.BigCellPresentations.torusPart hA) q) ∧
    (Desingularization.Functorial.BigCellPresentations.laterParts hA).Pairwise (_root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K)) ∧
    (∀ q ∈ Desingularization.Functorial.BigCellPresentations.blockParts hA, ∀ q' ∈ Desingularization.Functorial.BigCellPresentations.laterParts hA, _root_.Desingularization.SemistableReduction.BallPresentations.Commutes (⊥ : Subalgebra k K) q q') ∧
    (∀ p ∈ Desingularization.Functorial.BigCellPresentations.torusPart hA :: Desingularization.Functorial.BigCellPresentations.blockParts hA, Desingularization.Functorial.TorusFamilyChains.AbsorbsPresentation (Desingularization.Functorial.BigCellPresentations.torusPart hA :: Desingularization.Functorial.BigCellPresentations.blockParts hA) p) ∧ (Desingularization.Functorial.BigCellPresentations.torusPart hA).IsGroupLaw := by
  have hTB : ∀ q ∈ Desingularization.Functorial.BigCellPresentations.blockParts hA ++
      Desingularization.Functorial.BigCellPresentations.laterParts hA, q.T = 0 ∧ q.IsGroupLaw := by
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact Desingularization.Functorial.BigCellPresentations.blockParts_group hA q h
    · exact Desingularization.Functorial.BigCellPresentations.laterParts_group hA q h
  refine ⟨⟨Desingularization.Functorial.BigCellPresentations.torusPart_T hA,
      Desingularization.Functorial.BigCellPresentations.torusPart_sign hA,
      Desingularization.Functorial.BigCellPresentations.torusPart_rank hA⟩,
    fun q hq => ⟨(hTB q hq).1, (hTB q hq).2,
      Desingularization.Functorial.RestrictedCoordinates.fixes_blocks_translation hA T hTu q hq,
      Desingularization.Functorial.Commutation.torus_commutes_all hA q hq⟩,
    Desingularization.Functorial.Commutation.translation_pairwise_commute hA,
    Desingularization.Functorial.Commutation.blocks_commute_translation hA,
    Desingularization.Functorial.BigCellPresentations.blocks_absorbing hA,
    Desingularization.Functorial.BigCellPresentations.torusPart_group hA⟩

end Desingularization.Functorial.TaylorExpansion
