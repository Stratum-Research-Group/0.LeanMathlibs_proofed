import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers
open Desingularization.SemistableReduction.BallPresentations

universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def MonomialPairPrincipalizable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π J0 J1 : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  SncSpace X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J0 → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J1 → (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J0 R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J0 R) →
  (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt J1 R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J1 R) →
  ∃ T : BlowupTower X π, T.ConditionAlpha ∧ (∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (T.divisors i.castSucc) (T.centers i)) ∧
    ∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal J0 J1)) R ∧
      _root_.Desingularization.LogRegularModels.IsMonomialIdeal T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal J0 J1)) R

end Desingularization.WeakFactorization.MonomialTowers
