import Desingularization.SemistableReduction.LevelSubgroups.DeckValueFiberSupNorms
import Desingularization.SemistableReduction.LevelSubgroups.TriangularAutomorphismDefs
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem forallLevel_sameFiberNorm_and_norm_eq_displacementNorm {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hDE : ExistsDeckExtension k p)
    (hST : LevelTaylorProperties k p .top) (hFibersPermutedByIsometries : FibersPermutedByIsometries k p) (hUU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hUE : UniversalPolydiscs.IsometryExtends.{u}) :
    ForallLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckProperties Y.S₀ hj →
      ∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → IsDeckValue Y δ₀ a → HasSameFiberSupNorms Y.S hj 0 a ∧ ‖a‖ = displacementNorm δ₀ := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hsj Y hS₀ δ₀ a hδ hval
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  obtain ⟨d, hd⟩ := hDE K P v η n t s j hj hv hF hsj Y hS₀ δ₀ hδ
  have hST' := hST K P v η n t s j hj hv hF hsj Y
  have hT : TaylorProperties Y := ⟨hST'.1, hST'.2.1, hST'.2.2⟩
  have hFiberPreserving : IsFiberPreservingUnderIsometries Y.S hj := hFibersPermutedByIsometries K P v η hF.vff hF.thick hv n t j hj Y.S Y.T.big hF.sep
  refine ⟨?_, norm_eq_displacementNorm Y hδ.1 hval⟩
  exact hasSameFiberSupNorms_zero_of_deckValue Y hUU hUE hT hFiberPreserving hδ (hS₀.disp δ₀ hδ) hd hval

end Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries
