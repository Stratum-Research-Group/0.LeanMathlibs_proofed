import Desingularization.WeakFactorization.BoundaryReductions
import Desingularization.WeakFactorization.Assembly.WallZigzags
import Desingularization.WeakFactorization.ToroidalFans.SimplicialComplexes
import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCrossing
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u
variable (k : Type u) [Field k]

def SncOfPrincipalOff : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D t : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety X → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X t → (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt t R) → (∀ R ∈ X, t R ⊆ R) → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X D t →
  (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R) → ∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings t R

def PermissibleCenterOfSubDivisor : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D t C : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety X → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X t → (∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt t R) → (∀ R ∈ X, t R ⊆ R) → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X D t →
  (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R) → IsPermissibleCenter X D C → IsPermissibleCenter X t C

def WeightedBoundaryOffBoundary : Prop := ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K)
  (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) (N' : ℕ) (Dt : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → IsWeightedModelData F Wd N' Dt →
  (∀ R ∈ Wd.base, (1 : L) ∈ Wd.boundary R → (1 : L) ∈ F.pullbackIdeal Y D₂ R) → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (weightedModel F Wd N') Dt (_root_.Desingularization.LogRegularModels.pullback Y D₂)

def ChamberBoundaryOffBoundary : Prop := ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K)
  (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) (C : Chamber F) (Xr : _root_.Desingularization.LogRegularModels.Model k K) (Dr : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → (∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) → (Wd.minus = C ∨ Wd.plus = C) →
  IsChamberResolution F C Xr Dr → (∀ R ∈ Wd.base, (1 : L) ∈ Wd.boundary R → (1 : L) ∈ F.pullbackIdeal Y D₂ R) → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem Xr Dr (_root_.Desingularization.LogRegularModels.pullback Y D₂)

def ChamberBoundaryOffBoundary' [PerfectField k] : Prop := ChamberBoundaryOffBoundary k

def SideCanonicalWithBoundary : Prop := ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] [PerfectField k]
  (S : Desingularization.WeakFactorization.ToricTowers.WallSideData k K L) (D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K), S.Admissible → S.WeightedDominates → _root_.Desingularization.LogRegularModels.IsNormalVariety S.baseSpace → _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.baseSpace S.centerIdeal → IsModel S.baseSpace S.centerIdeal S.restrictedSpace →
  IsRegularSpace S.restrictedSpace → (∀ Rt ∈ S.weightedSpace, ∃ R1 ∈ S.chamber.space, _root_.Desingularization.LogRegularModels.Dominates Rt R1) →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.baseSpace D₂ → (∀ R ∈ S.baseSpace, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem S.restrictedSpace S.restrictedDivisor (_root_.Desingularization.LogRegularModels.pullback S.baseSpace D₂) →
  ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal S.weightedSpace J ∧ (∀ R ∈ S.weightedSpace, (1 : K) ∈ S.divisorAbove R → (1 : K) ∈ J R) ∧ IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace J) ∧
    _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace J) ∧ ZigzagWithBoundary S.baseSpace S.centerIdeal D₂ S.restrictedSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace J) ∧ (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback S.weightedSpace S.divisorAbove) R) ∧
    ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup S.weightedSpace J, ∀ R ∈ S.weightedSpace, _root_.Desingularization.LogRegularModels.Dominates R' R → Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k S.divisorAbove R R'

def StarSubdivisionPermissibleStep : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ)
  (ξ : Fin m → Subalgebra k K) (Δ₀ Δ₁ Δ₂ : Desingularization.WeakFactorization.RegularFan m) (τ : Finset (Fin m → ℤ)),
  Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ → Desingularization.WeakFactorization.ToroidalFans.IsFanOf X ξ Δ₀ →
  Δ₁.IsRefinement Δ₀ → Δ₁.IsProjectiveOver Δ₀ → Δ₂.IsRefinement Δ₀ → Δ₂.IsProjectiveOver Δ₀ → Δ₂.IsStarSubdivision Δ₁ τ →
  ∃ C : _root_.Desingularization.LogRegularModels.IdealSheaf k K, IsPermissibleCenter (Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) (_root_.Desingularization.LogRegularModels.pullback X D) C ∧
    (∀ R ∈ Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback X D R → (1 : K) ∈ C R) ∧
    Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₂ = _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) C

def ToricZigzagWithBoundary : Prop := Desingularization.WeakFactorization.ToricWeakFactorization → ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
  (X : _root_.Desingularization.LogRegularModels.Model k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (m : ℕ) (ξ : Fin m → Subalgebra k K) (KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ → IsModel Y I X → (∀ R ∈ X, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ D R) →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal X KK → (∀ R ∈ X, _root_.Desingularization.LogRegularModels.IsMonomialIdeal D KK R) → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup X KK) → (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X KK, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X D) R) →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → (∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X D (_root_.Desingularization.LogRegularModels.pullback Y D₂) →
  ZigzagWithBoundary Y I D₂ (_root_.Desingularization.LogRegularModels.normalizedBlowup X KK) X

def WallZigzagOfFanWithBoundary : Prop := Desingularization.WeakFactorization.ToricWeakFactorization → ∀ (K : Type u) [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
  (W : _root_.Desingularization.LogRegularModels.Model k K) (D Jp Jm : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I →
  _root_.Desingularization.LogRegularModels.IsNormalVariety W → _root_.Desingularization.LogRegularModels.IsCoherentIdeal W D → (∀ R ∈ W, _root_.Desingularization.LogRegularModels.IsLogRegular D R) → IsModel Y I W →
  (∀ R ∈ W, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R → (1 : K) ∈ D R) →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal W Jp → (∀ R ∈ W, (1 : K) ∈ D R → (1 : K) ∈ Jp R) → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup W Jp) →
  (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Jp, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback W D) R) →
  (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Jp, ∀ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R → Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k D R R') →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal W Jm → (∀ R ∈ W, (1 : K) ∈ D R → (1 : K) ∈ Jm R) → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup W Jm) →
  (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Jm, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback W D) R) →
  (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W Jm, ∀ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R → Desingularization.WeakFactorization.ToroidalFans.ToricChartOver k D R R') →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → (∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) → Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem W D (_root_.Desingularization.LogRegularModels.pullback Y D₂) →
  ZigzagWithBoundary Y I D₂ (_root_.Desingularization.LogRegularModels.normalizedBlowup W Jp) (_root_.Desingularization.LogRegularModels.normalizedBlowup W Jm)

def WallZigzagComposition' : Prop := (∀ (k : Type u) [Field k], SideCanonicalWithBoundary.{u} k) → (∀ (k : Type u) [Field k], WeightedBoundaryOffBoundary.{u} k) →
  (∀ (k : Type u) [Field k] [PerfectField k], ChamberBoundaryOffBoundary'.{u} k) → (∀ (k : Type u) [Field k] [PerfectField k], WallZigzagOfFanWithBoundary.{u} k) →
  Desingularization.WeakFactorization.ToricWeakFactorization → Desingularization.WeakFactorization.ZigzagAcrossWallWithBoundary.{u}

end Desingularization.WeakFactorization.WallCrossing
