import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GenericSolutionOfSmallSolution
import Desingularization.SemistableReduction.StableCharts.TransportAgreesAtBase
import Desingularization.SemistableReduction.StableCharts.SmallSolutionExistence
import Desingularization.SemistableReduction.StableCharts.GaussSolutionsOverImage
import Desingularization.SemistableReduction.StableCharts.GaussSolutionsOverSymmImage
import Desingularization.SemistableReduction.StableCharts.FullValuationJacobianBound
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ProductChartPushforward

section
variable {k κ : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

theorem isIsometricOnAdjoinAndInverse_of_standingHypotheses (Y : PushedEmbedding X) (H : StandingHypotheses K₀ T a FF ℓA X Y) : IsIsometricOnAdjoinAndInverse Y := by
  obtain ⟨hBig, hC⟩ := EquivariantActions.largeAndComplete k κ p H.inf
  have := hC
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ImmediateExtensions.IsTrivialOnBase k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation _) := fun c hc => by
    rw [NormedField.valuation_apply]; ext; simpa using hBig.triv c hc
  have hE0 : HasLocalMonomialization (normValuation _) K₀ := by
    have h := H.elu K₀.val
    rwa [IntermediateField.fieldRange_val] at h
  have hEK : HasLocalMonomialization (normValuation _) (adjoinTuple K₀ T) :=
    (torusInvariantGaussAndLocalMonomialization_of_perfectBaseField hw K₀ j T N a H.ess H.ai H.ga fun i => (H.tor i).elim fun t ht => ⟨FF t, ht⟩).2 hE0
  have htr : Algebra.trdeg k (adjoinTuple (adjoinTuple K₀ T) a) < Cardinal.aleph0 :=
    (JacobianBound.trdeg_adjoinTuple_le (adjoinTuple K₀ T) a).trans_lt (Cardinal.add_lt_aleph0
      (Desingularization.SemistableReduction.EquivariantActions.ActionExtension.trdeg_adjoinTuple_finite K₀ T H.ess)
      (Cardinal.natCast_lt_aleph0))
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have h := H.ga.1 i
    have : ‖a i‖₊ = 1 := h
    rw [← coe_nnnorm, this]; rfl
  exact GaussSolutions.isIsometricOnAdjoinAndInverse_of_exists_solutions hBig htr ha Y (GaussSolutions.transportAgreesAtBase_of_largeField hBig henselianFunctionsAreRestrictedPowerSeries restrictedPowerSeriesGaussNorm Y)
    (GaussSolutions.closeExtensionProperty_of_hasLocalMonomialization hBig hEK H.ga)
    (GaussSolutions.existsGenericSolution_of_existsSmallSolution Y (GaussSolutions.existsSmallSolution hBig H.ga Y) (GaussSolutions.solutionsGaussOverImage hBig H.ga Y))
    (GaussSolutions.existsGenericSolutionInverse_of_existsSmallSolutionSymm Y (GaussSolutions.existsSmallSolutionSymm hBig H.ga Y) (GaussSolutions.solutionsGaussOverSymmImage_of_isGaussTuple hBig H.ga Y))
    (GaussSolutions.GaussBound.isGaussTuple_normalizedParameter Y)

theorem isIsometricOnAdjoin_of_standingHypotheses (Y : PushedEmbedding X) (H : StandingHypotheses K₀ T a FF ℓA X Y) : IsIsometricOnAdjoin Y :=
  isIsometricOnAdjoin_of_isIsometricOnAdjoinAndInverse (isIsometricOnAdjoinAndInverse_of_standingHypotheses Y H)

end
end ProductChartPushforward
end Desingularization.SemistableReduction.FormalFlows
