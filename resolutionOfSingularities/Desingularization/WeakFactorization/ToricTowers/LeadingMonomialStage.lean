import Desingularization.WeakFactorization.ToricTowers.StageProperties
import Desingularization.WeakFactorization.ToricTowers.PresentationOfTest
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisMonomials
import Desingularization.WeakFactorization.WallCharts.LocalWallIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem tower_spaces_eq_of_prefix {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T T1 : MonomialTowers.BlowupTower X π)
    (hpre : ∀ (q : Fin T1.length) (hq : q.val < T.length), T1.centers q = T.centers ⟨q, hq⟩) (hlen : T.length ≤ T1.length) :
    ∀ i (hi : i ≤ T.length), T1.spaces ⟨i, by omega⟩ = T.spaces ⟨i, by omega⟩ := by
  intro i
  induction i with
  | zero =>
    intro _
    show T1.spaces 0 = T.spaces 0
    exact T1.5.trans T.5.symm
  | succ i ih =>
    intro hi
    have e1 : T1.spaces ⟨i + 1, by omega⟩ =
        _root_.Desingularization.LogRegularModels.normalizedBlowup (T1.spaces ⟨i, by omega⟩) (T1.centers ⟨i, by omega⟩) :=
      T1.7 ⟨i, by omega⟩
    have e2 : T.spaces ⟨i + 1, by omega⟩ =
        _root_.Desingularization.LogRegularModels.normalizedBlowup (T.spaces ⟨i, by omega⟩) (T.centers ⟨i, by omega⟩) :=
      T.7 ⟨i, by omega⟩
    rw [e1, e2, ih (by omega), hpre ⟨i, by omega⟩ (show i < T.length by omega)]

theorem tower_exists_dominated {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T1 : MonomialTowers.BlowupTower X π) (i : ℕ) :
    ∀ j (hj : j ≤ T1.length) (_hij : i ≤ j), ∀ R ∈ T1.spaces ⟨j, by omega⟩,
      ∃ R0 ∈ T1.spaces ⟨i, by omega⟩, _root_.Desingularization.LogRegularModels.Dominates R R0 := by
  intro j
  induction j with
  | zero =>
    intro _ hij R hR
    obtain rfl : i = 0 := by omega
    exact ⟨R, hR, dominates_refl R⟩
  | succ j ih =>
    intro hj hij R hR
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h
      exact ⟨R, hR, dominates_refl R⟩
    · have e : T1.spaces ⟨j + 1, by omega⟩ =
          _root_.Desingularization.LogRegularModels.normalizedBlowup (T1.spaces ⟨j, by omega⟩) (T1.centers ⟨j, by omega⟩) :=
        T1.7 ⟨j, by omega⟩
      rw [e] at hR
      simp only [_root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_ofPred_eq] at hR
      obtain ⟨R1, hR1, -, -, -, -, -, -, hd⟩ := hR
      obtain ⟨R0, hR0, hd0⟩ := ih (by omega) (by omega) R1 hR1
      exact ⟨R0, hR0, dominates_comp hd hd0⟩

theorem tower_last_over_of_prefix {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T T1 : MonomialTowers.BlowupTower X π)
    (hpre : ∀ (q : Fin T1.length) (hq : q.val < T.length), T1.centers q = T.centers ⟨q, hq⟩) (hlen : T.length ≤ T1.length) :
    Desingularization.SemistableReduction.BirationalAlgebra.LiesOver T1.last T.last := by
  intro R hR
  have hR' : R ∈ T1.spaces ⟨T1.length, by omega⟩ := hR
  obtain ⟨R0, hR0, hd⟩ := tower_exists_dominated T1 T.length T1.length le_rfl hlen R hR'
  rw [tower_spaces_eq_of_prefix T T1 hpre hlen T.length le_rfl] at hR0
  exact ⟨R0, hR0, hd⟩

end

section
variable (k : Type u) [Field k] [PerfectField k]

theorem leading_monomial_stage_of_ideal_generation (hII : GradedIdealIsIdealSheaf k) : LocalMonomialStep k := by
  haveI := Desingularization.PerfectBaseField.of_perfectField k
  have hNV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hCI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hP := leading_monomial_presentation_of_test k
  have hC := WallCharts.ToricLogCharts.toric_chart_of_isChartAt k
  have hWL := WallCharts.wall_ideal_local_toric k
  intro K L _ _ _ _ S T r T1 done doneS Sg w hH hSg hcard hw hI
  have hne : Sg.Nonempty := by
    rw [← Finset.card_pos]
    have := hH.4
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hI
  have hTn : _root_.Desingularization.LogRegularModels.IsNormalVariety T.last := (hH.5 (Fin.last _)).2
  have hT1n : _root_.Desingularization.LogRegularModels.IsNormalVariety T1.last := (h3 (Fin.last _)).2
  have hlo : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver T1.last T.last :=
    tower_last_over_of_prefix T T1 h2 h1
  have hloc : ∀ {W : _root_.Desingularization.LogRegularModels.Model k K},
      _root_.Desingularization.LogRegularModels.IsNormalVariety W → ∀ {P : Subalgebra k K}, P ∈ W →
        Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra P := by
    intro W hW P hP
    obtain ⟨A, -, hPA, -⟩ := hNV.pt hW hP
    exact (hSP.spec_iff.mp hPA).1
  have hcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal T1.last (pulledGradedIdeal S T Sg w) :=
    (hCI.pull_idl hTn (isOpen_self k hT1n) hlo (hII K L S T r hH Sg hSg hne w)).1
  refine ⟨hcoh, ?_⟩
  intro R hR
  obtain ⟨x, hx, hRx⟩ := h5 R hR
  obtain ⟨R0, hR0, d1, d2, a, -, W, -, -, -, -, hW5⟩ := h9 x hx R hR hRx
  have heq : pulledGradedIdeal S T Sg w R =
      coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R :=
    pulledGradedIdeal_eq (fun R1 hR1 d => hNV.dom_eq hTn hR1 hR0 (hloc hT1n hR) d d1)
      (fun R' hR' x' hx' hd l => hWL K L S hH.1 x' hx' R' hR' hd l) hx hR0 (hloc hTn hR0) d1 d2 a Sg w
  obtain ⟨A, hA, hRA, hAW⟩ := hNV.pt hT1n hR
  have hnz : ∃ e ∈ coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R, e ≠ 0 := by
    obtain ⟨G, -, -, ⟨f, hfG, hf0⟩, hgen⟩ := hcoh A hA hAW
    refine ⟨f, ?_, hf0⟩
    rw [← heq, hgen R hRA]
    exact Submodule.subset_span hfG
  have hgood := hC K L _ _ _ _ x _ hx (chart_at_of_side_ok hH.1 hx).1
  obtain ⟨Pp, -, -, -, -⟩ := hP K (S.chamberIndex x) S.bound S.sign R T1.lastDivisor _ W hgood ⟨A, hA, hRA⟩
    (hW5 Sg hSg hcard w) hnz
  exact ⟨⟨Pp.coordinates, Pp.2, Pp.coefficient', Pp.unit, Pp.5, Pp.initialSize, Pp.size, heq.trans Pp.8, Pp.9⟩⟩

end

end Desingularization.WeakFactorization.ToricTowers
