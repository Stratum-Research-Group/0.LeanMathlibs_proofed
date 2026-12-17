import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.CompatibleFamilyGroupLaw
import Desingularization.SemistableReduction.StableCharts.BallLiftingGaussExtension
import Desingularization.SemistableReduction.StableCharts.FullValuationJacobianBound
import Desingularization.SemistableReduction.StableCharts.ExtraVariablesGaussTuple
import Desingularization.SemistableReduction.StableCharts.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.StableCharts.HenselizationPointExtension
import Desingularization.SemistableReduction.StableCharts.ResidueProductChart
import Desingularization.SemistableReduction.StableCharts.ChartHenselizationClosed
import Desingularization.SemistableReduction.StableCharts.TorusInvariantMonomialization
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

theorem isGroupLaw_of_isCompatibleFamily (Y : PushedEmbedding X) (H : StandingHypotheses K₀ T a FF ℓA X Y) (hE₁ : HasLocalMonomialization (normValuation _) Y.Q.fieldRange) :
    ∀ t Φ₁, IsCompatibleFamily Y t Φ₁ → Φ₁.IsGroupLaw := by
  intro t Φ₁ hC
  obtain ⟨hBig, hCS⟩ := EquivariantActions.largeAndComplete k κ p H.inf
  have := hCS
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ∀ c : k, c ≠ 0 → normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ) (algebraMap k (Desingularization.AbsorbingWords.RealHahnSeries κ) c) = 1 := fun c hc => by
    rw [NormedField.valuation_apply]; ext; simpa using hBig.triv c hc
  have hLF : ChartHenselizationClosed k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation _) := chartHenselizationClosed_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw)
  have hK₀ : HasLocalMonomialization (normValuation _) K₀ := by
    have h0 := H.elu K₀.val
    rwa [IntermediateField.fieldRange_val] at h0
  have hEK : HasLocalMonomialization (normValuation _) (adjoinTuple K₀ T) :=
    ((torusInvariantGaussAndLocalMonomialization_of_perfectBaseField hw) K₀ j T N a H.ess H.ai H.ga (fun i => by
      obtain ⟨s, hs⟩ := H.tor i; exact ⟨FF s, hs⟩)).2 hK₀
  have hJ := PushedValuationExistence.jacobianBound k κ p H.inf (adjoinTuple K₀ T) H.vff hEK N a H.ga n FF nA ℓA
  have hBQ := BallLemma.ballLemmaAcrossValuations k κ p H.inf (adjoinTuple K₀ T) H.vff hEK N a H.ga n FF nA ℓA
  have hg1 := isGaussTuple_append_extraVariables_fieldRange henselianFunctionsAreRestrictedPowerSeries Y H.ga
  have hF₁ := EmbeddingFieldRange.isFullValuation_fieldRange_of_jacobianBound PushedValuationExistence.jacobianBound Y H hE₁
  exact Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw.isGroupLaw_of_isCompatibleFamily hw (existsProductChart hw) (pointsExtendToHenselization hw) hLF (Charts.TrivialOnBase.expNegEpsMonotoneTendstoOne_of_isTrivialOnBase hw)
    (Charts.TrivialOnBase.existsLiftOfNearPoint_of_isTrivialOnBase hw) hJ hBQ Y H.preserves_center_lowers_corank H.ga hg1 hE₁ hF₁ H.cap t Φ₁ hC

end
end ProductChartPushforward
end Desingularization.SemistableReduction.FormalFlows
