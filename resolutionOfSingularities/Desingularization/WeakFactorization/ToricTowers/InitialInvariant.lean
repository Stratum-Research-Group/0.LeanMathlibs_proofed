import Desingularization.WeakFactorization.ToricTowers.Domination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

theorem anchorOf_eq_some {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
    {S : WallSideData k K L} {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} {x R0 : Subalgebra k K} (h : Nonempty (ToricAnchor S T r x R0)) :
    ∃ a, anchorOf S T r x R0 = some a := by
  refine ⟨Classical.choice h, ?_⟩
  unfold anchorOf
  exact dif_pos h

variable (k : Type u) [Field k] [PerfectField k]

theorem initial_invariant_of_stages (hT1 : CoefficientIdealOfToric k) (hLM : LogMonomialOfLevel' k) (hC : GoodChartOfIsChartAt k) : InitialInvariant k := by
  intro K L _ _ _ _ S T r hH
  obtain ⟨hAd, -, -, -, hReg, hOne, hLies, hTor, hLev⟩ := hH
  refine TowerInvariant.mk le_rfl (fun q hq => rfl) hReg hOne hLies id (by simp) (by simp) ?_
  intro x hx R hR hRx
  obtain ⟨hchart, -, hvar⟩ := chart_at_of_side_ok hAd hx
  have hgood : GoodChart (S.chamberIndex x) :=
    hC K L S.fieldMap _ _ S.wallSpace x (S.chamberIndex x) hx hchart
  have hsg : S.sign = 1 ∨ S.sign = -1 := by
    unfold WallSideData.Admissible at hAd
    exact hAd.1
  have hN : 0 < S.bound := side_index_pos S
  obtain ⟨tor, htor⟩ := hLev x hx R hR hRx
  obtain ⟨cf, hexp, hgr⟩ := hT1 K (S.chamberIndex x) S.bound S.sign R T.lastDivisor tor hgood hN hsg
  obtain ⟨a, ha⟩ := anchorOf_eq_some (S := S) (T := T) (r := r) (x := x) (R0 := R)
    ⟨ToricAnchor.mk tor htor cf hexp hgr⟩
  refine ⟨R, hR, dominates_refl R, hRx, a, ha, ?_⟩
  clear ha
  obtain ⟨tor', hlev', cf', hexp', -⟩ := a
  exact ⟨tor', subset_rfl, rfl, hlev', ⟨cf', rfl⟩,
    fun Sg hSg hcard w => hLM K (S.chamberIndex x) S.bound S.sign R T.lastDivisor tor' S.weights r
      hgood hN hsg hvar hlev' cf' hexp' Sg hSg hcard w⟩

end Desingularization.WeakFactorization.ToricTowers
