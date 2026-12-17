import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

structure ToricAnchor (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (x R0 : Subalgebra k K) where
  toric : ToricChartData (S.chamberIndex x) S.bound S.sign R0 T.lastDivisor
  weight_hypothesis : LevelCondition toric S.weights r
  characterFamily : CoefficientFamily toric
  rationalExponent_lt_one : ∀ l i, toric.coordinateExponent i (characterFamily.coefficient l) < 1
  graded_ideal_eq_chart_ideal : ∀ Sg w, gradedIdealSum (chartWeightIdeal (S.chamberIndex x)) S.bound S.sign Sg w R0 = coefficientIdeal (S.chamberIndex x) characterFamily.coefficient Sg w R0

noncomputable def anchorOf (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (x R0 : Subalgebra k K) :
    Option (ToricAnchor S T r x R0) := by
  classical exact if h : Nonempty (ToricAnchor S T r x R0) then some (Classical.choice h) else none

def pulledGradedIdeal (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (Sg : Finset ℤ) (w : ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  _root_.Desingularization.LogRegularModels.pullback T.last (gradedIdealSum S.weightIdeal S.bound S.sign Sg w)

noncomputable def towerWeightSumIdeal (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (Sg : Finset ℤ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K := fun R =>
  _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ x ∈ S.wallSpace.space, ∃ R0 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R0 ∧ _root_.Desingularization.LogRegularModels.Dominates R0 x ∧ ∃ a, anchorOf S T r x R0 = some a ∧
    ∃ w ∈ Finset.range S.bound, ∃ g ∈ coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R,
      f = g ^ S.bound * (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap)}

noncomputable def towerWeightIdeal (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (Sg : Finset ℤ) (w : ℕ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  fun R => _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ x ∈ S.wallSpace.space, ∃ R0 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R0 ∧ _root_.Desingularization.LogRegularModels.Dominates R0 x ∧ ∃ a, anchorOf S T r x R0 = some a ∧
    ∃ g ∈ coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R, f = g ^ S.bound * (S.chamberIndex x).monomial ((S.bound : ℤ) • a.characterFamily.coefficient w - (w : ℤ) • a.toric.weightMap)}

def TrackedAlongTower (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ x ∈ S.wallSpace.space, ∀ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates R x → ∃ R0 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R0 ∧ _root_.Desingularization.LogRegularModels.Dominates R0 x ∧
    ∃ a, anchorOf S T r x R0 = some a ∧ ∃ W : ToricChartData (S.chamberIndex x) S.bound S.sign R D, W.UnitIndex ⊆ a.toric.UnitIndex ∧ W.weightMap = a.toric.weightMap ∧
      LevelCondition W S.weights r ∧ (∃ cf : CoefficientFamily W, cf.coefficient = a.characterFamily.coefficient) ∧
      ∀ Sg ⊆ S.weights, Sg.card + r = S.weights.card → ∀ w, IsLogMonomialWrtBasis W.toToricBasis (coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w) R

structure TowerHypotheses (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) : Prop where
  side_ok : S.Admissible
  base_ideal_isIdeal : _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.baseSpace S.centerIdeal
  base_isVariety : _root_.Desingularization.LogRegularModels.IsNormalVariety S.baseSpace
  lt_card_weights : r < S.weights.card
  regular_variety_stages : ∀ q, IsRegularSpace (T.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces q)
  centers_off_base_ideal : ∀ q : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces q.castSucc) (_root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal) (T.centers q)
  over_last : S.LiesOver T.last
  all_toric_last : S.ToricEverywhere T.last T.lastDivisor
  all_weight_hypothesis_last : S.AllLevelsGood T.last T.lastDivisor r

structure TowerInvariant (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor)
    (done doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K)) : Prop where
  length_le : T.length ≤ T1.length
  centers_prefix : ∀ (q : Fin T1.length) (hq : q.val < T.length), T1.centers q = T.centers ⟨q, hq⟩
  regular_variety_stages : ∀ q, IsRegularSpace (T1.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T1.spaces q)
  centers_off_base_ideal : ∀ q : Fin T1.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T1.spaces q.castSucc) (_root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal) (T1.centers q)
  over_last : S.LiesOver T1.last
  toricAll_of_toricAll : S.ToricAlongTower T → S.ToricAlongTower T1
  done_principal_monomial : ∀ J ∈ done, ∀ R ∈ T1.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal T1.lastDivisor J R
  done_subsets_principal : ∀ J ∈ doneS, ∀ R ∈ T1.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R
  tracked_last : TrackedAlongTower S T r T1.last T1.lastDivisor

end

section
variable (k : Type u) [Field k] [PerfectField k]

def DominatedPointUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X X' : _root_.Desingularization.LogRegularModels.Model k K) (R R1 R2 : Subalgebra k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety X → _root_.Desingularization.LogRegularModels.IsNormalVariety X' → R ∈ X' → R1 ∈ X → R2 ∈ X → _root_.Desingularization.LogRegularModels.Dominates R R1 → _root_.Desingularization.LogRegularModels.Dominates R R2 → R1 = R2

def KappaLifts : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R R' : Subalgebra k K) (D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D) (T' : ToricChartData X N sg R' D'),
  GoodChart X → _root_.Desingularization.LogRegularModels.Dominates R' R → T'.UnitIndex ⊆ T.UnitIndex → ∃ T'' : ToricChartData X N sg R' D', T''.toToricBasis = T'.toToricBasis ∧ T''.weightMap = T.weightMap

def GradedIdealIsIdealSheaf : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ), TowerHypotheses S T r → ∀ Sg ⊆ S.weights, Sg.Nonempty → ∀ w : ℤ,
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal T.last (gradedIdealSum S.weightIdeal S.bound S.sign Sg w)

def TowerWeightIdealIsIdealSheaf : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K), TowerHypotheses S T r → _root_.Desingularization.LogRegularModels.IsNormalVariety X → S.LiesOver X →
  TrackedAlongTower S T r X D → ∀ Sg ⊆ S.weights, Sg.card + r = S.weights.card →
  (∀ w : ℕ, w < S.bound → ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (pulledGradedIdeal S T Sg w) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal D (pulledGradedIdeal S T Sg w) R) →
  ∀ w : ℕ, w < S.bound → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (towerWeightIdeal S T r Sg w)

def TowerWeightIdealPrincipalMonomial : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K), TowerHypotheses S T r → _root_.Desingularization.LogRegularModels.IsNormalVariety X →
  TrackedAlongTower S T r X D → ∀ Sg ⊆ S.weights, Sg.card + r = S.weights.card → ∀ w : ℕ, w < S.bound → ∀ R ∈ X,
  Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (pulledGradedIdeal S T Sg w) R → _root_.Desingularization.LogRegularModels.IsMonomialIdeal D (pulledGradedIdeal S T Sg w) R →
  Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (towerWeightIdeal S T r Sg w) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal D (towerWeightIdeal S T r Sg w) R

def WeightIdealsTrivialAwayFromBase : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K), TowerHypotheses S T r → _root_.Desingularization.LogRegularModels.IsNormalVariety X → S.LiesOver X →
  TrackedAlongTower S T r X D → ∀ R ∈ X, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal R → ∀ Sg ⊆ S.weights, Sg.Nonempty → ∀ w : ℕ,
  (1 : K) ∈ pulledGradedIdeal S T Sg w R ∧ (1 : K) ∈ towerWeightIdeal S T r Sg w R

def PrincipalMonomialLifts : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (J D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R R' : Subalgebra k K),
  Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R' → _root_.Desingularization.LogRegularModels.Dominates R' R → J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J R) → (∀ f ∈ D' R', f ∈ _root_.Desingularization.LogRegularModels.radical R' (_root_.Desingularization.LogRegularModels.spanIn R' (D R))) →
  Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R → _root_.Desingularization.LogRegularModels.IsMonomialIdeal D J R → Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R' ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal D' J R'

def KeyConditionAtPoint : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : ToricChart k K) (N : ℕ) (sg : ℤ)
  (R : Subalgebra k K) (D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T : ToricChartData X N sg R D) (cf : CoefficientFamily T) (Λ Sg : Finset ℤ) (w : ℤ),
  GoodChart X → Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R → 0 < N → (sg = 1 ∨ sg = -1) → Sg ⊆ Λ → (∀ j, IsVariableCoordinate X j → X.weight (variableExponent X j) ∈ Λ) →
  D R ⊆ R → IsLogMonomialWrtBasis T.toToricBasis (coefficientIdeal X cf.coefficient Sg w) R → (∃ e ∈ coefficientIdeal X cf.coefficient Sg w R, e ≠ 0) → (1 : K) ∉ C R →
  MonomialTowers.CoordinatesFor D (coefficientIdeal X cf.coefficient Sg w) C R → ∃ Tc, CoordinatesWithCenter T.toToricBasis Tc C R ∧ KeyCondition T.toToricBasis Tc

def InitialInvariant : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ), TowerHypotheses S T r → TowerInvariant S T r T [] []

def PrincipalizationStep : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (done doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K))
  (Sg : Finset ℤ) (w : ℕ), TowerHypotheses S T r → Sg ⊆ S.weights → Sg.card + r = S.weights.card → w < S.bound →
  (∀ J ∈ done, ∃ Sg' : Finset ℤ, ∃ w' : ℕ, J = pulledGradedIdeal S T Sg' w') → doneS = [] →
  TowerInvariant S T r T1 done doneS → ∃ T2 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor, TowerInvariant S T r T2 (pulledGradedIdeal S T Sg w :: done) doneS

def SumIdealStep : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (done doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K))
  (Sg : Finset ℤ), TowerHypotheses S T r → Sg ⊆ S.weights → Sg.card + r = S.weights.card →
  (∀ J ∈ done, ∃ Sg' : Finset ℤ, ∃ w' : ℕ, J = pulledGradedIdeal S T Sg' w') →
  (∀ Sg' ⊆ S.weights, Sg'.card + r = S.weights.card → ∀ w : ℕ, w < S.bound → pulledGradedIdeal S T Sg' w ∈ done) →
  (∀ J ∈ doneS, ∃ Sg' ⊆ S.weights, Sg'.card + r = S.weights.card ∧ J = towerWeightSumIdeal S T r Sg') →
  TowerInvariant S T r T1 done doneS → ∃ T2 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor, TowerInvariant S T r T2 done (towerWeightSumIdeal S T r Sg :: doneS)

def HypothesisAdvances : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (done doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K)),
  TowerHypotheses S T r → TowerInvariant S T r T1 done doneS →
  (∀ Sg ⊆ S.weights, Sg.card + r = S.weights.card → (∀ w : ℕ, w < S.bound → pulledGradedIdeal S T Sg w ∈ done) ∧ towerWeightSumIdeal S T r Sg ∈ doneS) →
  S.AllLevelsGood T1.last T1.lastDivisor (r + 1)

end

end Desingularization.WeakFactorization.ToricTowers
