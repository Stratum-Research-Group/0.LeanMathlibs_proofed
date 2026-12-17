import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GroupLawOfMatchingPoints
import Desingularization.LogResolution.StableChartRefinement.FamilyParamsGaussTuple
import Desingularization.LogResolution.StableChartRefinement.HenselianRestrictedPowerSeries
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.ValuationCharts.TrivialValuationDerivations
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ValuationCharts.NewtonIteration
import Desingularization.LogResolution.ValuationCharts.LocalUniformizationDescent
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

theorem hasGroupLaw_of_fixesParameterAndMatchesPoints (hJB : PushedJacobianBound.{u}) (hPushedBallLemmaOfMem : PushedBallLemmaOfMem.{u}) (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) (hE₁ : HasLocalMonomialization Y.pushedGround (normValuation _) Y.Q.fieldRange) :
    ∀ t Φ₁, FixesParameterAndMatchesPoints Y t Φ₁ → Φ₁.HasGroupLaw := by
  intro t Φ₁ hC
  obtain ⟨hBig, hCS⟩ := AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf
  have := hCS
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc => by
    rw [NormedField.valuation_apply]; ext; simpa using hBig.triv c hc
  have hLF : ChartHenselizationClosed k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation _) := chartHenselizationClosed_of_chartIsIntegrallyClosed hw (LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw)
  have hEK := H.hasLocalMonomialization_adjoinTuple
  have hJ := hJB k κ p H.inf κg (adjoinTuple K₀ T) H.vff hEK N a H.ga n FF nA ℓA
  have hBQ := hPushedBallLemmaOfMem k κ p H.inf κg (adjoinTuple K₀ T) H.vff hEK N a H.ga n FF nA ℓA
  have hg1 := isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y H.ga
  have hF₁ := H.preserves_center_lowers_corank.2.2.2.2.2.2
  exact Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw.hasGroupLaw_of_fixesParameterAndMatchesPoints hw (existsProductChart hw) (pointsExtendToHenselization hw) hLF (LocalUniformizationCharts.TrivialOnGroundField.expNegEpsProperties_of_isTrivialOn hw)
    (LocalUniformizationCharts.TrivialOnGroundField.existsExtensionOfNearPoint_of_isTrivialOn hw) hJ hBQ Y H.preserves_center_lowers_corank H.ga hg1 hE₁ hF₁ H.cap t Φ₁ hC

end
end PushedFamilies
end Desingularization.LogResolution.PushedBall
