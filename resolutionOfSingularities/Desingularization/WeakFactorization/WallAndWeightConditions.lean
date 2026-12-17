import Desingularization.WeakFactorization.ToricPointHypotheses
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u

def WeightIdealProductIsIdeal : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (B : _root_.Desingularization.LogRegularModels.Model k L) (W : _root_.Desingularization.LogRegularModels.Model k K) (charts : Set (Subalgebra k L)), F.IsCover B W charts →
  ∀ S : Finset ℤ, ∑ l ∈ S, l = 0 → (∀ l ∈ S, ∀ R0 ∈ W, ∃ f ∈ weightIdeal F charts l R0, f ≠ 0) →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal W (idealProduct (weightIdeal F charts) S)

def WallDivisorIdealIsIdeal : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (B : _root_.Desingularization.LogRegularModels.Model k L) (W : _root_.Desingularization.LogRegularModels.Model k K) (charts : Set (Subalgebra k L)) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L), F.IsCover B W charts →
  _root_.Desingularization.LogRegularModels.IsNormalVariety B → _root_.Desingularization.LogRegularModels.IsNormalVariety W → _root_.Desingularization.LogRegularModels.IsCoherentIdeal B D → F.grading.IsInvariantIdeal B D → (∀ l : ℤ, ∀ R0 ∈ W, ∃ f ∈ weightIdeal F charts l R0, f ≠ 0) →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal W (wallDivisorIdeal F charts D)

def WallDivisorRadicalEq : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (R0 : Subalgebra k K) (Ch : ToricChart k K),
  R0 ∈ Wd.space → Ch.IsChartAt F Wd R0 →
  _root_.Desingularization.LogRegularModels.radical R0 (wallDivisorIdeal F Wd.charts Wd.boundary R0) = _root_.Desingularization.LogRegularModels.radical R0 (Ch.monomial '' Ch.boundaryExponents Ch.exponentCone)

def WeightProductOffLocus : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y I) (N' : ℕ),
  Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem Wd.space (_root_.Desingularization.LogRegularModels.pullback Y I) (idealProduct (weightIdeal F Wd.charts) (weightRange N'))

end Desingularization.WeakFactorization
