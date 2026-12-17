import Foliation.Curves.GaloisCharts.GoodnessSaturationCoarseModel

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

def ChartSubstepsImplyOrbifoldChartModel : Prop :=
  ExistsFiniteEquationPieceCover.{u} → IntegralClosureGaloisProperties.{u} → ChartDerivationPreservesIntegralClosure.{u} → ResolutionLocalRingsProperties.{u} → NotGoodDerivationHasIncreasingDivisorialValuation.{u} →
  ChartDerivationNotIncreasingOverNonLcLocus.{u} → ChartDerivationGoodOverLcLocus.{u} → ExistsLogCanonicalSaturationCover.{u} →
  GaloisDescendedPieceProperties.{u} → DescendedResolutionComplete.{u} → DescendedResolutionSeparatedAcrossCharts.{u} → DescendedResolutionDominatesModel.{u} → DescendedResolutionIsoOverLcLocus.{u} →
  ExistsAbelianEtaleQuotientChart.{u} → ExistsLogCanonicalOrbifoldChartModel.{u}

section TrivialChartExamples

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

example (D : Derivation k K K) : IsChartDerivation k D (1 : K) (1 : K) D := by
  intro a; simp

example : IsGaloisChart k (⊤ : Subalgebra k K) 1 (1 : K) (1 : K) (1 : K) (integralClosureIn k (⊤ : Subalgebra k K) K) := by
  refine ⟨inferInstance, inferInstance, Nat.one_pos, by simp, IsPrimitiveRoot.one, ?_, rfl⟩
  exact eq_top_iff.2 fun x _ => (bot_le : ⊥ ≤ IntermediateField.adjoin K _) (IntermediateField.mem_bot.2 ⟨x, rfl⟩)

example : comapBaseField k K (⊤ : Subalgebra k K) = ⊤ := by
  ext x; simp [comapBaseField]

example : IsLocalRingOfPiece k (⊤ : Subalgebra k K) ⊤ := by
  refine ⟨⊥, Ideal.isPrime_bot, ?_⟩
  ext z
  simp only [Algebra.coe_top, Set.mem_univ, true_iff]
  exact ⟨⟨z, trivial⟩, 1, by simp, by simp⟩

end TrivialChartExamples

end Foliation.Curves.GaloisCharts
