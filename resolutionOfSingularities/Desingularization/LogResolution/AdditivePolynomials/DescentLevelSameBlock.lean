import Desingularization.LogResolution.AdditivePolynomials.SmallDisplacementSameBlock
import Desingularization.LogResolution.AdditivePolynomials.TangentModelTriangularAutomorphism
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FiberAtZero
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem forallDescentLevel_sameBlock_and_norm_eq_displacement {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hDE : ExistsDeckExtensionToLevelField k p)
    (hST : TaylorProperties k p .top) (hFibersPermutedByIsometries : IsometriesPermuteFibersOfSeparatingBasis k p) (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) :
    ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformProperties Y.S₀ hj →
      ∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → IsDeckDisplacementValue Y δ₀ a → SameBlock Y.S hj 0 a ∧ ‖a‖ = displacement δ₀ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y hsF heF hkap hS₀ δ₀ a hδ hval
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  obtain ⟨d, hd⟩ := hDE K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap hS₀ δ₀ hδ
  have hST' := hST K P v G η n t s e' j hj hv hF hsj Y hsF heF hkap
  have hT : TaylorExpansionProperties Y := ⟨hST'.1, hST'.2.1, hST'.2.2⟩
  have hFiberPreserving : IsometriesPermuteFibers Y.S hj :=
    hFibersPermutedByIsometries K P v G η hF.vff hF.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S Y.T.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF)
  refine ⟨?_, ?_⟩
  · exact sameBlock_zero_of_displacement_lt_one Y hUU hUE hT hFiberPreserving hδ (hS₀.disp δ₀ hδ) hd hval
  · exact norm_eq_displacement_of_isDeckDisplacementValue Y hδ.1 hval

end Desingularization.LogResolution.AnalyticFrames.FiberAtZero
