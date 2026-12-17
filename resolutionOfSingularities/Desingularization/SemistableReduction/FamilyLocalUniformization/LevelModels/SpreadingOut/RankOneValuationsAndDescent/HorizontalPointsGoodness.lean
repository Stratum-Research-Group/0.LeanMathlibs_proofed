import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalChartCover
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GradedModelChart
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem exists_le_forall_fin_of_exists_le {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] :
    ∀ (n : ℕ) (P : Fin n → Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K → Prop), (∀ k L₀, ∃ L₁, L₀ ≤ L₁ ∧ ∀ L, L₁ ≤ L → P k L) →
      ∀ L₀ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, ∃ L₁, L₀ ≤ L₁ ∧ ∀ L, L₁ ≤ L → ∀ k, P k L
  | 0, _, _, L₀ => ⟨L₀, le_rfl, fun _ _ k => k.elim0⟩
  | n + 1, P, h, L₀ => by
    obtain ⟨L₁, h01, h1⟩ := exists_le_forall_fin_of_exists_le n (fun k => P k.succ) (fun k => h k.succ) L₀
    obtain ⟨L₂, h12, h2⟩ := h 0 L₁
    refine ⟨L₂, le_trans h01 h12, fun L hL k => ?_⟩
    induction k using Fin.cases with
    | zero => exact h2 L hL
    | succ k => exact h1 L (le_trans h12 hL) k

theorem eventuallyGoodAtHorizontalPoints_of_eventuallyGoodOnHorizontalChart (hGC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodChartOverValuationRing.{u}) (hG : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyGoodOnHorizontalChart.{u}) : _root_.Desingularization.SemistableReduction.LevelSubrings.EventuallyGoodAtHorizontalPoints.{u} := by
  intro kk _ _ g K _ _ j F hπ hne
  obtain ⟨L₀⟩ := hne
  obtain ⟨n, B, c, d, y, W, hB, hcov⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.horizontalChartsCoverHorizontalPoints kk g K j F (hGC kk g) hπ
  obtain ⟨L₁, _, h1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_forall_fin_of_exists_le n (fun k L => ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (B k), Desingularization.LogRegularModels.IsLogRegular L.uniformizerIdeal (L.comapSubalgebra R))
    (fun k L₀ => hG kk g K (B k) (c k) (d k) (y k) (W k) (hB k) L₀) L₀
  refine ⟨L₁, fun L hL R hR hV => ?_⟩
  obtain ⟨k, hk⟩ := hcov R hR hV
  exact h1 L hL k R hk

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
