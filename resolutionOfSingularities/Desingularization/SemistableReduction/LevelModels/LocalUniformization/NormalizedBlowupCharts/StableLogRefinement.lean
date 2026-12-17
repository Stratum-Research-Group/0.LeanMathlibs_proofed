import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.UniformRadius
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCellDecomposition
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem hasCenter_of_dominates {w : SeminormPoint vk K} {R S : Subalgebra vk.integer K} (hS : w.HasCenter S) (hd : Dominates S R) : w.HasCenter R := by
  refine ⟨hd.1.trans hS.1, fun f hf => ⟨(hS.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hS.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h
    exact (hd.2 ⟨hf, h⟩).2

def SameCenter.ofSameCenter {η η' : SeminormPoint vk K} (C : FramedSemistableRing η) (h : η'.HasCenter C.R) (hx' : ∀ a, IsUnitIn η'.R (C.x' a)) : FramedSemistableRing η' :=
  { C with cen := h, x'unit := hx' }

end

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_isStableIdeal_isLogRefinement (hSR : BallFamilies.ExistsStableSncRefinement vk) (hC : LogTaylorCalculus vk) (hN : CommutativeAlgebra.NormalizedBlowupProperties vk) (hPt : ValuationPointProperties vk)
    (A : LocalizedFrame vk) {Ξ : IdealSheaf vk A.K} (hΞ : A.IsStableIdeal Ξ) :
    ∃ Ξ₁, A.IsStableIdeal Ξ₁ ∧ IsLogRefinement A.F Ξ Ξ₁ ∧ ∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F Ξ w → HasLogCoordinatesAtCenter A.F Ξ₁ w ∧
      (∀ x, IsCenterOnModel A.F Ξ₁ w x → IsSemistableAt A.boundaryIdeal x) ∧
      ∀ J, A.F.IsAdmissibleIdeal A.variety J → ∀ r, 0 ≤ r → r ≤ 1 → supNormOnBall A.F Ξ₁ J r w = supNormOnBall A.F Ξ J r w := by
  obtain ⟨Ξ₁, hS1, hOver, hlast⟩ := hSR A Ξ hΞ
  have hvar : IsSeparatedVariety (normalizedBlowup A.variety Ξ) := (hN.var A.F.var hΞ.1.1).1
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

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCellDecomposition
