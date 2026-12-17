import Desingularization.WeakFactorization.BirationalCobordism.BirationalCobordisms
import Desingularization.WeakFactorization.Wall.GradedExtensionsAndWalls
import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Gluing
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

def NormalizedBlowupOfUnit : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (W : _root_.Desingularization.LogRegularModels.Model k K)
  (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety W → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J → (∀ R ∈ W, (1 : K) ∈ J R) → _root_.Desingularization.LogRegularModels.normalizedBlowup W J = W

def WallJoin : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (Xm Xp : _root_.Desingularization.LogRegularModels.Model k K) (Dm Dp : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → IsChamberResolution F Wd.minus Xm Dm → IsChamberResolution F Wd.plus Xp Dp → Zigzag Y I Xm Xp

def PullbackPullbackUnit : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (W X V : _root_.Desingularization.LogRegularModels.Model k K)
  (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K), _root_.Desingularization.LogRegularModels.IsNormalVariety W → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J → _root_.Desingularization.LogRegularModels.IsNormalVariety X → _root_.Desingularization.LogRegularModels.IsNormalVariety V → R ∈ V →
  (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback X (_root_.Desingularization.LogRegularModels.pullback W J) R → (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback W J R

def WeightedVarietyAtLambda : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L]
  [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (R0 : Subalgebra k K)
  (C : ToricChart k K) (N' : ℕ), C.IsChartAt F Wd R0 → C.IsNormalized N' →
  ∀ j, Desingularization.WeakFactorization.ToricTowers.IsVariableCoordinate C j → C.weight (Desingularization.WeakFactorization.ToricTowers.variableExponent C j) ∈ weightRange N'

def PullbackPullbackUnit' : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (W Wo V : _root_.Desingularization.LogRegularModels.Model k K)
  (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K), _root_.Desingularization.LogRegularModels.IsNormalVariety W → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J → _root_.Desingularization.LogRegularModels.IsNormalVariety Wo → (∀ R1 ∈ Wo, ∃ R0 ∈ W, _root_.Desingularization.LogRegularModels.Dominates R1 R0) →
  _root_.Desingularization.LogRegularModels.IsNormalVariety V → R ∈ V → (∃ R1 ∈ Wo, _root_.Desingularization.LogRegularModels.Dominates R R1) → (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback W J R → (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Wo (_root_.Desingularization.LogRegularModels.pullback W J) R

def CanonicalSides : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (S : Desingularization.WeakFactorization.ToricTowers.WallSideData k K L), S.Admissible → S.WeightedDominates → _root_.Desingularization.LogRegularModels.IsNormalVariety S.baseSpace → _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.baseSpace S.centerIdeal → IsModel S.baseSpace S.centerIdeal S.restrictedSpace →
  IsRegularSpace S.restrictedSpace → (∀ Rt ∈ S.weightedSpace, ∃ R1 ∈ S.chamber.space, _root_.Desingularization.LogRegularModels.Dominates Rt R1) →
  ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.weightedSpace J ∧ (∀ R ∈ S.weightedSpace, (1 : K) ∈ S.divisorAbove R → (1 : K) ∈ J R) ∧ IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace J) ∧
    _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace J) ∧ Zigzag S.baseSpace S.centerIdeal S.restrictedSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace J) ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback S.weightedSpace S.divisorAbove) R) ∧
    ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace J, ∀ R ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R' R → Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k S.divisorAbove R R'

def PullbackIdealOnVariety : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (Z V : _root_.Desingularization.LogRegularModels.Model k K)
  (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Z → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Z J → _root_.Desingularization.LogRegularModels.IsNormalVariety V → Desingularization.SemistableReduction.BirationalAlgebra.LiesOver V Z → _root_.Desingularization.LogRegularModels.IsCoherentIdeal V (_root_.Desingularization.LogRegularModels.pullback Z J)

def RelativeModelIsVariety : Prop := ∀ {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] (Z W' : _root_.Desingularization.LogRegularModels.Model k K)
  (DZ J₁ DW : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Z → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Z DZ → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Z J₁ → _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup Z J₁) → _root_.Desingularization.LogRegularModels.IsNormalVariety W' →
  Desingularization.SemistableReduction.BirationalAlgebra.LiesOver W' Z → Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup Z J₁) W' →
  (∀ R ∈ Z, (1 : K) ∈ DZ R → (1 : K) ∈ J₁ R) → (∀ R ∈ W', (1 : K) ∈ DW R → (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Z DZ R) →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal W' (_root_.Desingularization.LogRegularModels.pullback Z J₁) ∧ (∀ R ∈ W', (1 : K) ∈ DW R → (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Z J₁ R) ∧ _root_.Desingularization.LogRegularModels.normalizedBlowup W' (_root_.Desingularization.LogRegularModels.pullback Z J₁) = _root_.Desingularization.LogRegularModels.normalizedBlowup Z J₁

end Desingularization.WeakFactorization.Gluing
