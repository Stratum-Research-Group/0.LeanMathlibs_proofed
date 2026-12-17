import Desingularization.LogResolution.StableChartRefinement.ThetaPushNearPoint
import Desingularization.LogResolution.StableChartRefinement.FullOfMonomialization
import Desingularization.LogResolution.StableChartRefinement.CloseMovesAndJacobianBound
import Desingularization.LogResolution.HahnFieldEmbeddings.UniformNearnessAmbient
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization

def UniformizableAtImageAmbient : Prop := Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (j : ℕ)
  (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) (N n nA : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a)
  (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedValuation X),
  StandingHypotheses K₀ T a FF ℓA X Y → HasLocalMonomialization Y.pushedGround (normValuation _) Y.Q.fieldRange

theorem uniformlyNearOfClose_hahn_of_uniformizableAtImageAmbient (hE : UniformizableAtImageAmbient.{u}) : Desingularization.LogResolution.AdditiveWords.StandingHypotheses.{u} fun k κ _ _ _ p => ∀ (κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)) (K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (j : ℕ) (T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ) (N n nA : ℕ) (a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) (FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a)
    (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (X : ChartTower p (adjoinTuple K₀ T) a FF ℓA) (Y : PushedValuation X),
    StandingHypotheses K₀ T a FF ℓA X Y → UniformlyNearOfClose Y := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K₀ j T N n nA a FF ℓA X Y H
  have hE₁ := hE k κ p hrk κg K₀ j T N n nA a FF ℓA X Y H
  exact Desingularization.LogResolution.AdditiveWords.uniformlyNearOfCloseAmbient k κ p hrk κg K₀ j T N n nA a FF ℓA X Y H PushedValuation.pushedJacobianBound hE₁
    H.preserves_center_lowers_corank.2.2.2.2.2.2

theorem thetaPushNearPointHahn_of_uniformizableAtImageAmbient (hE : UniformizableAtImageAmbient.{u}) : ThetaPushNearPointHahn.{u} := by
  intro k κ _ _ _ _ _ p _ _ hrk κg K₀ j T N n nA a FF ℓA X Y H
  obtain ⟨hBig, hCS⟩ := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p hrk
  have := hCS
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  exact thetaPushNearPoint_of_uniformlyNearOfClose hBig Y H.preserves_center_lowers_corank H.ga (uniformlyNearOfClose_hahn_of_uniformizableAtImageAmbient hE k κ p hrk κg K₀ j T N n nA a FF ℓA X Y H)

end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
