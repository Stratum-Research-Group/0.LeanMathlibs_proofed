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

variable (k : Type u) [Field k] [PerfectField k]

theorem hypothesis_advances_of_stages (hL : LastLevel' k) (hC : GoodChartOfIsChartAt k) (hA : WeightIdealLocal' k) (hD : DominatedPointUnique k) :
    HypothesisAdvances k := by
  unfold LastLevel' at hL
  unfold GoodChartOfIsChartAt at hC
  unfold WeightIdealLocal' at hA
  unfold DominatedPointUnique at hD
  unfold HypothesisAdvances
  intro K L _ _ _ _ S T r T1 done doneS hH hI hdone
  obtain ⟨hAdm, -, -, hr, hTreg, -, -, -, -⟩ := hH
  obtain ⟨-, -, hT1reg, -, -, -, hdoneP, hdoneSP, htrack⟩ := hI
  have hsign : S.sign = 1 ∨ S.sign = -1 := hAdm.1
  have hWnorm : _root_.Desingularization.LogRegularModels.IsNormalVariety S.wallSpace.space := S.wallSpace.9
  have hTnorm : _root_.Desingularization.LogRegularModels.IsNormalVariety T.last := (hTreg (Fin.last _)).2
  have hT1norm : _root_.Desingularization.LogRegularModels.IsNormalVariety T1.last := (hT1reg (Fin.last _)).2
  unfold WallSideData.AllLevelsGood
  intro x hx R hR hRx
  obtain ⟨R0, hR0, hRR0, hR0x, a, ha, W, -, hWw, hWlev, ⟨cf, hcf⟩, -⟩ := htrack x hx R hR hRx
  refine ⟨W, ?_⟩
  have hxL := isLocal_of_mem_variety k hWnorm hx
  have hR0L := isLocal_of_mem_variety k hTnorm hR0
  have hA' : ∀ R' : Subalgebra k K, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' →
      ∀ x' ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R' x' →
        ∀ l, S.weightIdeal l R' = chartWeightIdeal (S.chamberIndex x') l R' :=
    fun R' hRL x' hx' hd l => hA K L S hAdm x' hx' R' hRL hd l
  have hxU : ∀ x' ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x' → x' = x :=
    fun x' hx' hd => hD K S.wallSpace.space T1.last R x' x hWnorm hT1norm hR hx' hx hd hRx
  have hR0U : ∀ R1 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R1 → R1 = R0 :=
    fun R1 h1 hd => hD K T.last T1.last R R1 R0 hTnorm hT1norm hR h1 hR0 hd hRR0
  have hchart := chart_at_of_side_ok hAdm hx
  refine hL K (S.chamberIndex x) S.bound S.sign R _ W cf S.weights r
    (hC K L S.fieldMap _ _ S.wallSpace x (S.chamberIndex x) hx hchart.1)
    (side_index_pos S) hsign hchart.2.2 hr
    (exists_exponent_of_mem_weights hAdm hA' hx hxL) hWlev ?_
  intro Sg hSg hcard
  obtain ⟨hpull, hsum⟩ := hdone Sg hSg hcard
  have hpe : ∀ w : ℤ, pulledGradedIdeal S T Sg w R = coefficientIdeal (S.chamberIndex x) cf.coefficient Sg w R := by
    intro w
    rw [hcf]
    exact pulledGradedIdeal_eq hR0U hA' hx hR0 hR0L hRR0 hR0x a Sg w
  refine ⟨fun w hw0 hwN => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hw0
    have hn : n < S.bound := by exact_mod_cast hwN
    have hP := hdoneP _ (hpull n hn) R hR
    unfold IsPrincipalAt _root_.Desingularization.LogRegularModels.IsMonomialIdeal at hP ⊢
    rw [← hpe]
    exact hP
  · obtain ⟨g0, hg0⟩ := hdoneSP _ hsum R hR
    unfold IsPrincipalAt
    refine ⟨g0, ?_⟩
    rw [← hg0]
    show _root_.Desingularization.LogRegularModels.spanIn R _ = _
    unfold towerWeightSumIdeal
    congr 1
    ext f
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨w, hw, g, hg, rfl⟩
      refine ⟨x, hx, R0, hR0, hRR0, hR0x, a, ha, w, hw, g, ?_, ?_⟩
      · rw [← hcf]; exact hg
      · rw [hcf, hWw]
    · rintro ⟨x', hx', R0', hR0', h1, h2, a', ha', w, hw, g, hg, rfl⟩
      obtain rfl := hxU x' hx' (dominates_comp h1 h2)
      obtain rfl := hR0U R0' hR0' h1
      obtain rfl := Option.some.inj (ha.symm.trans ha')
      refine ⟨w, hw, g, ?_, ?_⟩
      · rw [hcf]; exact hg
      · rw [hcf, hWw]

end Desingularization.WeakFactorization.ToricTowers
