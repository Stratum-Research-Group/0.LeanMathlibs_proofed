import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FullValuationJacobianBoundAt
import Desingularization.SemistableReduction.StableCharts.ImageTupleFieldRange
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ProductChartPushforward
namespace EmbeddingFieldRange

section
variable {k κ : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA}

theorem isFullValuation_fieldRange_of_jacobianBound (hJ : JacobianBound.{u}) (Y : PushedEmbedding X) (H : StandingHypotheses K₀ T a FF ℓA X Y)
    (hHasLocalMonomialization : HasLocalMonomialization (normValuation _) Y.Q.fieldRange) : IsFullValuation (normValuation _) Y.Q.fieldRange := by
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
  exact _root_.Desingularization.SemistableReduction.FormalFlows.FieldRangeMonomialization.isFullValuation_fieldRange_of_jacobianBoundAt hw (hJ k κ p H.inf (adjoinTuple K₀ T) H.vff hEK N a H.ga n FF nA ℓA) Y H.preserves_center_lowers_corank hHasLocalMonomialization

end
end EmbeddingFieldRange
end ProductChartPushforward
end Desingularization.SemistableReduction.FormalFlows
