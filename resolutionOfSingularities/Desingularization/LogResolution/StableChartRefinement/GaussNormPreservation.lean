import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GenericSolutionOfBounded
import Desingularization.LogResolution.StableChartRefinement.TransitionAtBasePoint
import Desingularization.LogResolution.StableChartRefinement.BoundedSolutionsOfHahnField
import Desingularization.LogResolution.StableChartRefinement.GenericSolution
import Desingularization.LogResolution.StableChartRefinement.GenericInverseSolution
import Desingularization.LogResolution.StableChartRefinement.FullOfMonomialization
import Desingularization.LogResolution.StableChartRefinement.LocalMonomialization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedFamilies

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem automorphismAndInversePreserveGaussNorm_of_standingHypotheses (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) : AutomorphismAndInversePreserveGaussNorm Y := by
  obtain ⟨hBig, hC⟩ := AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hEK : HasLocalMonomialization κg (normValuation _) (adjoinTuple K₀ T) := H.hasLocalMonomialization_adjoinTuple
  have htr : IsSmall (adjoinTuple (adjoinTuple K₀ T) a) := X.isSmall.adjoinTuple a
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have h := H.ga.1 i
    have h1 : ‖a i‖₊ = 1 := h
    rw [← coe_nnnorm, h1]; rfl
  exact GenericSolutions.automorphismAndInversePreserveGaussNorm_of_solutions hBig htr ha Y (GenericSolutions.imageEqTransitionAtBasePoint_of_isLargeHahnField hBig presentedFunctionTateExpansion restrictedPowerSeriesGaussNorm Y)
    (GenericSolutions.extendsOfClose hBig hEK H.ga)
    (GenericSolutions.existsGenericSolution_of_existsBounded Y (GenericSolutions.existsBoundedSolution_of_isLargeHahnField hBig H.ga Y) (GenericSolutions.solutionIsGeneric_of_isLargeHahnField hBig H.ga Y))
    (GenericSolutions.existsGenericInverseSolution_of_existsBounded Y (GenericSolutions.existsBoundedInverseSolution_of_isLargeHahnField hBig H.ga Y) (GenericSolutions.inverseSolutionIsGeneric_of_isLargeHahnField hBig H.ga Y))
    (GenericSolutions.GaussBound.isGaussTuple_normalizedParameter Y)

theorem automorphismPreservesGaussNorm_of_standingHypotheses (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) : AutomorphismPreservesGaussNorm Y :=
  automorphismPreservesGaussNorm_of_automorphismAndInverse (automorphismAndInversePreserveGaussNorm_of_standingHypotheses Y H)

end
end PushedFamilies
end Desingularization.LogResolution.PushedBall
