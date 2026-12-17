import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ValuationLift
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator

theorem deckCardinality_of_deckExtension {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hDE : DeckExtension k p) (hST : chartDatumTaylorExpansion k p .top) (hPointHom : pointHom k p) (hBlockHom : blockHom k p) (hTC : tangentComparison k p)
    (hUU : HullDynamics.unitSubgroup.{u} p) (hUE : HullDynamics.universalExtension.{u}) (hBE : HullDynamics.largeExtension.{u} k) : deckCardinality k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hsj Y hS₀ hS
  refine ⟨fun δ₀ a hδ hval =>
    isInSameBlock_zero_and_norm_eq_supNorm hDE hST hPointHom hUU hUE K P v η n t s j hj hv hF hsj Y hS₀ δ₀ a hδ hval,
    fun a ha => ?_⟩
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete Y.T.big.sph
  have hST' := hST K P v η n t s j hj hv hF hsj Y
  have hT : TaylorData Y := ⟨hST'.1, hST'.2.1, hST'.2.2⟩
  have hPolynomialHom : polynomialHom Y.S hj := hPointHom K P v η hF.vff hF.thick hv n t j hj Y.S Y.T.big hF.sep
  have hHB' := hBlockHom K P v η hF.vff hF.thick hv n t j hj Y.S Y.T.big hF.sep
  have hDE' : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, BaseFieldExtension Y δ₀ d := fun δ₀ h =>
    hDE K P v η n t s j hj hv hF hsj Y hS₀ δ₀ h
  refine exists_lift_of_hasBoundedCoeffs Y hUU hUE hBE hT hPolynomialHom hHB'.2.1 hHB'.2.2.1 hDE'
    (fun E S₀' S' hM => ?_) hS₀ hS a ha
  exact (hTC K E.Q v (E.i.comp η) hF.vff hF.thick (fun g => by simp [E.iso, hv]) n t j hj
    E.big hF.sep).1 S₀' S' hM

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
