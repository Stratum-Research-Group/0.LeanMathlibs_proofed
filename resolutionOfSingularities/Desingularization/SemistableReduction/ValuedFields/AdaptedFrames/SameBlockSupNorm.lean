import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockDerivative
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TangentComparison
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

theorem isInSameBlock_zero_and_norm_eq_supNorm {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hDE : DeckExtension k p)
    (hST : chartDatumTaylorExpansion k p .top) (hPointHom : pointHom k p) (hUU : HullDynamics.unitSubgroup.{u} p) (hUE : HullDynamics.universalExtension.{u}) :
    ExistsChartDatumEverywhere k p .top fun {_ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformationProperties Y.S₀ hj →
      ∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → valuationAt Y δ₀ a → IsInSameBlock Y.S hj 0 a ∧ ‖a‖ = Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hsj Y hS₀ δ₀ a hδ hval
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  obtain ⟨d, hd⟩ := hDE K P v η n t s j hj hv hF hsj Y hS₀ δ₀ hδ
  have hST' := hST K P v η n t s j hj hv hF hsj Y
  have hT : TaylorData Y := ⟨hST'.1, hST'.2.1, hST'.2.2⟩
  have hPolynomialHom : polynomialHom Y.S hj := hPointHom K P v η hF.vff hF.thick hv n t j hj Y.S Y.T.big hF.sep
  refine ⟨?_, ?_⟩
  · exact sameBlock_of_deckTransformation Y hUU hUE hT hPolynomialHom hδ (hS₀.disp δ₀ hδ) hd hval
  · exact norm_eq_supNorm Y hδ.1 hval

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
