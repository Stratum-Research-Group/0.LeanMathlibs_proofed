import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelComponents.BlowupAndPullbackDefinitions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.SncCondition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.FunctionFieldModelsAreSnc (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Y : Scheme.{u}) (πY : Y.IdealSheafData) {ι : Type} (BY : ι → Set Y),
    (∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) → (∀ n, IsClosed (BY n)) →
    (⋃ n, BY n) = (πY.support : Set Y) → (∀ y ∈ (πY.support : Set Y), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt Y BY πY y) →
  ∀ (S : Scheme.{u}) [IsIntegral S] (j : S ⟶ Y) [IsOpenImmersion j] (Kf : Type u) [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf),
  ∀ x : S, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (M.idealOfSheaf (πY.comap j)) (M.point x)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncFunctionFieldModels.SncCondition
