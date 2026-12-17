import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.DeckValue
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AnalyticFrames.FiberAtZeroTaylorSeries

theorem deckValuesEqSameFiber_of_existsDeckExtension {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hDE : ExistsDeckExtension k p) (hST : LevelTaylorProperties k p .top) (hFibersPermutedByIsometries : FibersPermutedByIsometries k p) (hFiberNormHomogeneity : FiberNormHomogeneity k p) (hTC : StatesDifferByTriangularAut k p)
    (hUU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hUE : UniversalPolydiscs.IsometryExtends.{u}) (hBE : UniversalPolydiscs.ExistsBigExtension.{u} k) : DeckValuesCharacterizeSameFiberNorm k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hsj Y hS₀ hS
  refine ⟨fun δ₀ a hδ hval =>
    forallLevel_sameFiberNorm_and_norm_eq_displacementNorm hDE hST hFibersPermutedByIsometries hUU hUE K P v η n t s j hj hv hF hsj Y hS₀ δ₀ a hδ hval,
    fun a ha => ?_⟩
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hST' := hST K P v η n t s j hj hv hF hsj Y
  have hT : TaylorProperties Y := ⟨hST'.1, hST'.2.1, hST'.2.2⟩
  have hFiberPreserving : IsFiberPreservingUnderIsometries Y.S hj := hFibersPermutedByIsometries K P v η hF.vff hF.thick hv n t j hj Y.S Y.T.big hF.sep
  have hHB' := hFiberNormHomogeneity K P v η hF.vff hF.thick hv n t j hj Y.S Y.T.big hF.sep
  have hDE' : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricDeckExtension Y δ₀ d := fun δ₀ h =>
    hDE K P v η n t s j hj hv hF hsj Y hS₀ δ₀ h
  refine exists_isDeckTransformation_isDeckValue Y hUU hUE hBE hT hFiberPreserving hHB'.2.1 hHB'.2.2.1 hDE'
    (fun E S₀' S' hM => ?_) hS₀ hS a ha
  exact (hTC K E.Q v (E.i.comp η) hF.vff hF.thick (fun g => by simp [E.iso, hv]) n t j hj
    E.big hF.sep).1 S₀' S' hM

end Desingularization.SemistableReduction.AnalyticFrames
