import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.DisplacementValue
import Desingularization.LogResolution.AdditivePolynomials.EmbeddedResidueFieldCardinality
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AnalyticFrames.FiberAtZero

theorem deckValuesEqualSameBlock_of_isometryExtends {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hDE : ExistsDeckExtensionToLevelField k p) (hST : TaylorProperties k p .top) (hFibersPermutedByIsometries : IsometriesPermuteFibersOfSeparatingBasis k p) (hFiberNormHomogeneity : IsometriesTransitiveOnBlocksOfSeparatingBasis k p) (hTC : TangentModelsDifferByTriangularAut k p)
    (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hBE : FiberSystems.ExistsBigIsometricExtension.{u} k) : DeckValuesEqualSameBlock k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y hsF heF hkap hS₀ hS
  refine ⟨fun δ₀ a hδ hval =>
      forallDescentLevel_sameBlock_and_norm_eq_displacement hDE hST hFibersPermutedByIsometries hUU hUE K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap hS₀
        δ₀ a hδ hval,
    fun a ha => ?_⟩
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hST' := hST K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap
  have hT : TaylorExpansionProperties Y := ⟨hST'.1, hST'.2.1, hST'.2.2⟩
  have hFiberPreserving : IsometriesPermuteFibers Y.S hj :=
    hFibersPermutedByIsometries K P v G η hF.vff hF.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S Y.T.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF)
  have hHB' :=
    hFiberNormHomogeneity K P v G η hF.vff hF.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S Y.T.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF)
  have hDE' : ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricExtensionOfDeck Y δ₀ d := fun δ₀ h =>
    hDE K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap hS₀ δ₀ h
  refine exists_isDeckTransformation_isDeckDisplacementValue Y hUU hUE hBE hT hFiberPreserving hHB'.2.1 hHB'.2.2.1 hDE'
    (fun E S₀' S' hM => ?_) hS₀ hS a ha
  exact (hTC K E.Q v G (E.i.comp η) hF.vff hF.thick (fun g => by simp [E.iso, hv])
      (Desingularization.LogResolution.AnalyticFrames.EmbeddedRangeCardinal.cardLtResidueField_range_comp_embedding E (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y)) n t j hj E.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF)).1 S₀' S' hM

end Desingularization.LogResolution.AnalyticFrames
