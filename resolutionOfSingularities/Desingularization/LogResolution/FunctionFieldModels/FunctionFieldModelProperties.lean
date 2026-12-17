import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.SchemeModels
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]

def IsRegularAndNormalIffStalkImage : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K)
  (x : S), (IsRegularLocalRing (S.presheaf.stalk x) ↔ IsRegularLocalRing (M.stalkImage x)) ∧
    (IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.stalkImage x))

def IsVarietyOfNormalModel : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S] (M : FunctionFieldModel S k K),
  (∀ x, IsIntegrallyClosed (M.stalkImage x)) → Desingularization.LogRegularModels.IsNormalVariety M.space

def GoodOfIsRegularLocalRing [Desingularization.PerfectBaseField k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K),
  Desingularization.LogRegularModels.IsNormalVariety W → ∀ R ∈ W, IsRegularLocalRing R → (1 : K) ∈ π R → Desingularization.LogRegularModels.IsLogRegular π R

def IsIntegrallyClosedOfIsRegular [Desingularization.PerfectBaseField k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (S : Scheme.{u}) [IsIntegral S]
  (M : FunctionFieldModel S k K) (x : S), IsRegularLocalRing (M.stalkImage x) → IsIntegrallyClosed (M.stalkImage x)

end Desingularization.LogResolution.SchemeModels
