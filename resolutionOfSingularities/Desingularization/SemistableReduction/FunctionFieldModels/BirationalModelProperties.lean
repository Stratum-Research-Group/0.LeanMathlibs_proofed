import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModel
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

def StalkRegularIntegrallyClosedIff : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x : S), (IsRegularLocalRing (S.presheaf.stalk x) ↔ IsRegularLocalRing (M.stalkSubalgebra x)) ∧
    (IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.stalkSubalgebra x))

def IsVarietySpaceOfIntegrallyClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K),
  (∀ x, IsIntegrallyClosed (M.stalkSubalgebra x)) → Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks

def GoodOfRegularUnitIdeal [Desingularization.PerfectBaseField k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K),
  Desingularization.LogRegularModels.IsNormalVariety W → ∀ R ∈ W, IsRegularLocalRing R → (1 : K) ∈ π R → Desingularization.LogRegularModels.IsLogRegular π R

def IntegrallyClosedOfRegular [Desingularization.PerfectBaseField k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x : S), IsRegularLocalRing (M.stalkSubalgebra x) → IsIntegrallyClosed (M.stalkSubalgebra x)

end Desingularization.SemistableReduction.SchemeModels
