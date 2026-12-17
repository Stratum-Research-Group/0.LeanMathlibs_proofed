import Desingularization.WeakFactorization.ToricTowers.TrackingStep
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

section
variable (k : Type u) [Field k] [PerfectField k]

def LocalMonomialStep : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (done doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K))
  (Sg : Finset ℤ) (w : ℕ), TowerHypotheses S T r → Sg ⊆ S.weights → Sg.card + r = S.weights.card → w < S.bound → TowerInvariant S T r T1 done doneS →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal T1.last (pulledGradedIdeal S T Sg w) ∧ MonomialTowers.IsLogMonomial T1.lastDivisor (pulledGradedIdeal S T Sg w) T1.last

def KeyConditionStep : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (done doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K))
  (Sg : Finset ℤ) (w : ℕ) (T' : MonomialTowers.BlowupTower T1.last T1.lastDivisor), TowerHypotheses S T r → Sg ⊆ S.weights → Sg.card + r = S.weights.card →
  w < S.bound → TowerInvariant S T r T1 done doneS → (∀ q, MonomialTowers.SncSpace (T'.spaces q) (T'.divisors q) ∧ S.LiesOver (T'.spaces q)) →
  T'.Coordinates (pulledGradedIdeal S T Sg w) → ∀ q : Fin T'.length, AnchoredKeyCondition S T r (T'.spaces q.castSucc) (T'.divisors q.castSucc) (T'.centers q)

def AlphaStep : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (T' : MonomialTowers.BlowupTower X D), TowerHypotheses S T r →
  (∀ q, MonomialTowers.SncSpace (T'.spaces q) (T'.divisors q) ∧ S.LiesOver (T'.spaces q)) → T'.ConditionAlpha →
  ∀ q : Fin T'.length, AnchoredKeyCondition S T r (T'.spaces q.castSucc) (T'.divisors q.castSucc) (T'.centers q)

def CentersOffBaseStep : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T2 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (m : ℕ), S.Admissible → _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.baseSpace S.centerIdeal → _root_.Desingularization.LogRegularModels.IsNormalVariety S.baseSpace →
  (∀ q, IsRegularSpace (T2.spaces q) ∧ _root_.Desingularization.LogRegularModels.IsNormalVariety (T2.spaces q)) →
  (∀ q : Fin T2.length, q.val < m → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T2.spaces q.castSucc) (_root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal) (T2.centers q)) →
  (∀ q : Fin T2.length, m ≤ q.val → ∀ R ∈ T2.spaces q.castSucc, (1 : K) ∈ T2.divisors q.castSucc R → (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal R →
    (1 : K) ∈ T2.centers q R) →
  ∀ q : Fin T2.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T2.spaces q.castSucc) (_root_.Desingularization.LogRegularModels.pullback S.baseSpace S.centerIdeal) (T2.centers q)

def DoneIdealsLift : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (done doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K))
  (T' : MonomialTowers.BlowupTower T1.last T1.lastDivisor), TowerHypotheses S T r → TowerInvariant S T r T1 done doneS →
  (∀ J ∈ done, ∃ Sg' : Finset ℤ, ∃ w' : ℕ, J = pulledGradedIdeal S T Sg' w') →
  (∀ J ∈ doneS, ∃ Sg' ⊆ S.weights, Sg'.card + r = S.weights.card ∧ J = towerWeightSumIdeal S T r Sg') →
  (doneS ≠ [] → ∀ Sg' ⊆ S.weights, Sg'.card + r = S.weights.card → ∀ w : ℕ, w < S.bound → pulledGradedIdeal S T Sg' w ∈ done) →
  (∀ q, MonomialTowers.SncSpace (T'.spaces q) (T'.divisors q) ∧ S.LiesOver (T'.spaces q) ∧ TrackedAlongTower S T r (T'.spaces q) (T'.divisors q)) →
  (∀ J ∈ done, ∀ R ∈ T'.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal T'.lastDivisor J R) ∧ (∀ J ∈ doneS, ∀ R ∈ T'.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J R)

def SumPrincipal : Prop := ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L] (S : WallSideData k K L)
  (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (T1 : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (done doneS : List (_root_.Desingularization.LogRegularModels.IdealSheaf k K)) (Sg : Finset ℤ)
  (T' : MonomialTowers.BlowupTower T1.last T1.lastDivisor), TowerHypotheses S T r → Sg ⊆ S.weights → Sg.card + r = S.weights.card → TowerInvariant S T r T1 done doneS →
  (∀ w : ℕ, w < S.bound → pulledGradedIdeal S T Sg w ∈ done) →
  (∀ q, MonomialTowers.SncSpace (T'.spaces q) (T'.divisors q) ∧ S.LiesOver (T'.spaces q) ∧ TrackedAlongTower S T r (T'.spaces q) (T'.divisors q)) →
  (∀ R ∈ T'.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback T1.last (MonomialTowers.sumIdeal (fun t : Fin S.bound => towerWeightIdeal S T r Sg t))) R) →
  ∀ R ∈ T'.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (towerWeightSumIdeal S T r Sg) R

end

end Desingularization.WeakFactorization.ToricTowers
