import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.CubeCharts.UniformIdealNormBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {R S : Subalgebra k K} (hS : w.HasCenter S) (hd : Desingularization.LogRegularModels.Dominates S R) : w.HasCenter R := by
  refine ⟨hd.1.trans hS.1, fun f hf => ⟨(hS.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hS.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h
    exact (hd.2 ⟨hf, h⟩).2

def RegularCell.ofHasCenter {η η' : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (h : η'.HasCenter C.R) : LogCoordinateSystem η' :=
  { C with cen := h }

end

variable [Desingularization.PerfectBaseField k]

theorem exists_isLogRefinement_ballSup_eq (hSR : BallFamilies.ExistsStableSncRefinement k) (hC : NormCalculus k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hPt : SeminormPointProperties k)
    (A : LocalizedFrame k) {Ξ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hΞ : A.IsStable Ξ) :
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
