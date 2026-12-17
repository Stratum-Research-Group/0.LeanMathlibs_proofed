import Desingularization.SemistableReduction.LocalDominatingModels.BallSupLogRefinement
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LambdaBounds
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.ExistsLambdaRadius
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.ballSup_eq_of_isLogRefinement (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {s s' : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (hs' : A.IsStable s') (hLR : IsLogRefinement A.F s s')
    {w : A.Point} (hw : w ∈ A.F.tube A.space) {R y : Subalgebra k A.K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s') (hwR : w.HasCenter R)
    (hy : y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s) (hgy : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y) (hd : Desingularization.LogRegularModels.Dominates R y) :
    IsLogRegularAtCenterOnBlowup A.F s w ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F s' J r w = ballSup A.F s J r w := by
  have hCy : IsCenterOnNormalizedBlowup A.F s w y := ⟨hy, hasCenter_of_dominates hwR hd⟩
  have hCR : IsCenterOnNormalizedBlowup A.F s' w R := ⟨hR, hwR⟩
  have hLogBlowupPoint := (hLR w hw y R hCy hCR).2 hgy
  obtain ⟨hgR, -, hJ⟩ := C.lb.good A.pp hs.1 hs'.1 hw hCy hCR hgy hLogBlowupPoint
  exact ⟨⟨y, hCy, hgy⟩, hgR, fun J hJ' r h0 h1 => (hJ J hJ').2 r h0 h1⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.ballSup_mulIdeal_powIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) {s W g₂ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (hW : A.IsStable W)
    (h2 : A.IsStable g₂) {w : A.Point} (hw : w ∈ A.F.tube A.space) (hG : IsLogRegularAtCenterOnBlowup A.F s w) (hse2 : A.ModelBoundsTaylorNorm s g₂ w) (E ν : ℕ) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ballSup A.F s (mulIdeal W (mulIdeal (powIdeal s E) (powIdeal g₂ ν))) r w =
      ballSup A.F s (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal W) r w * (A.idealNorm s w ^ E * A.idealNorm g₂ w ^ ν) := by
  obtain ⟨η, hη, -, hJ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.exists_point_idealNorm_eq_ballSup C hs hw hG h0 h1
  have hStablePowIdeal := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.isStable_powIdeal C hs E
  have hGν := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.isStable_powIdeal C h2 ν
  have hH : A.IsStable (mulIdeal W (mulIdeal (powIdeal s E) (powIdeal g₂ ν))) := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.isStable_mulIdeal C hW (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.isStable_mulIdeal C hStablePowIdeal hGν)
  rw [← (hJ _ hH.1).1, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.idealNorm_mul_add_pow_integralClosure L hW (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.isStable_mulIdeal C hStablePowIdeal hGν) hη).1, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.idealNorm_mul_add_pow_integralClosure L hStablePowIdeal hGν hη).1,
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.idealNorm_mul_add_pow_integralClosure L hs hs hη).2.2.1, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.idealNorm_mul_add_pow_integralClosure L h2 h2 hη).2.2.1, (hJ W hW.1).1, (hJ s hs.1).1, (hJ g₂ h2.1).1,
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.ballSup_eq_idealNorm_of_modelBoundsTaylorNorm C hs hs hw (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.modelBoundsTaylorNorm_self C hs hw hG) h0 h1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.ballSup_eq_idealNorm_of_modelBoundsTaylorNorm C hs h2 hw hse2 h0 h1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius.ballSup_integralClosureIdeal L C FC hs hW hw hG h0 h1]

end Desingularization.SemistableReduction.Cubes.ExistsLambdaRadius
