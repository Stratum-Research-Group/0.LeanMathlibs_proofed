import Desingularization.SemistableReduction.StableCharts.ThetaPushNearShiftedPoint
import Desingularization.SemistableReduction.StableCharts.FullValuationJacobianBound
import Desingularization.SemistableReduction.StableCharts.BallLiftingGaussExtension
import Desingularization.SemistableReduction.EquivariantFamilies.UniformNearness
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization

def ELUpFieldRangeOfHyp : Prop := Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (j : ℕ)
  (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) (N n nA : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a)
  (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedEmbedding X),
  StandingHypotheses K₀ T a FF ℓA X Y → HasLocalMonomialization (normValuation _) Y.Q.fieldRange

theorem underStandingHypotheses_closeImpliesUniformlyNear (hE : ELUpFieldRangeOfHyp.{u}) : Desingularization.SemistableReduction.EquivariantActions.UnderStandingHypotheses.{u} fun k κ _ _ _ p => ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (j : ℕ) (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) (N n nA : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → IsometricFamily (adjoinTuple K₀ T) a)
    (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTowerData p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedEmbedding X),
    StandingHypotheses K₀ T a FF ℓA X Y → CloseImpliesUniformlyNear Y := by
  intro k κ _ _ _ _ _ p _ _ hrk K₀ j T N n nA a FF ℓA X Y H
  have hE₁ := hE k κ p hrk K₀ j T N n nA a FF ℓA X Y H
  exact Desingularization.SemistableReduction.EquivariantActions.closeImpliesUniformlyNearStanding k κ p hrk K₀ j T N n nA a FF ℓA X Y H PushedValuationExistence.jacobianBound hE₁
    (EmbeddingFieldRange.isFullValuation_fieldRange_of_jacobianBound PushedValuationExistence.jacobianBound Y H hE₁)

theorem thetaPushNearShiftedPointInHahnField_of_elUpFieldRange (hE : ELUpFieldRangeOfHyp.{u}) : ThetaPushNearShiftedPointInHahnField.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hCS⟩ := Desingularization.SemistableReduction.EquivariantActions.largeAndComplete k κ p hrk
  have := hCS
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact thetaPushNearShiftedPoint_of_closeImpliesUniformlyNear hBig Y H.preserves_center_lowers_corank H.ga (underStandingHypotheses_closeImpliesUniformlyNear hE k κ p hrk K₀ j T N n nA a FF ℓA X Y H)

end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
