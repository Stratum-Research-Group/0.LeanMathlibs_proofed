import Desingularization.SemistableReduction.CubeCharts.LogRefinementBallSup
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.UniformIdealNormBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

end

variable [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_isLogRefinement_ballSup_eq (hSR : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsStableSncRefinement k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hPt : SeminormPointProperties k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {Ξ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hΞ : A.IsStable Ξ) :
    ∃ Ξ₁, A.IsStable Ξ₁ ∧ IsLogRefinement A.F Ξ Ξ₁ ∧ ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenterOnBlowup A.F Ξ w → IsLogRegularAtCenterOnBlowup A.F Ξ₁ w ∧
      (∀ x, IsCenterOnNormalizedBlowup A.F Ξ₁ w x → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.uniformizerIdeal x) ∧
      ∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F Ξ₁ J r w = ballSup A.F Ξ J r w := by
  obtain ⟨Ξ₁, hS1, hOver, -, hlast⟩ := hSR A Ξ hΞ
  have hvar : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space Ξ) := (hN.var A.F.var hΞ.1.1).1
  have hLR : IsLogRefinement A.F Ξ Ξ₁ := by
    intro w hw R S hR hS
    obtain ⟨R', hR', hdom⟩ := hOver S hS.1
    have hc' := hasCenter_of_dominates hS.2 hdom
    have e : R' = R := hPt.cen_uniq hvar hR' hR.1 hc' hR.2
    subst e
    exact ⟨hdom, fun hg => (hlast S hS.1 R' hR.1 hdom hg).2⟩
  refine ⟨Ξ₁, hS1, hLR, fun w hw hg => ?_⟩
  obtain ⟨R, hCn, hgood⟩ := hg
  obtain ⟨S, hS, -⟩ := hC.cn.ex hS1.1 hw
  have hLogBlowupPoint := (hLR w hw R S hCn hS).2 hgood
  have hG := hC.lb.good A.pp hΞ.1 hS1.1 hw hCn hS hgood hLogBlowupPoint
  refine ⟨⟨S, hS, hG.1⟩, fun x hx => ?_, fun J hJ r h0 h1 => (hG.2.2 J hJ).2 r h0 h1⟩
  have e : x = S := (hC.cn.ex hS1.1 hw).unique hx hS
  subst e
  exact (hlast x hx.1 R hCn.1 (hLR w hw R x hCn hx).1 hgood).1

end Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
