import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.rationalFiberToSpecRat {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiber s ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.uliftRat.{u} :=
  pullback.snd s (Spec.map _root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.intCastRat.{u})

def _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.RationalFiberReducedFiniteType : Prop :=
  ∀ {X : Scheme.{u}} (s : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}), IsReduced X → LocallyOfFiniteType s → QuasiCompact s →
    IsReduced (_root_.Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange.genericFiber s) ∧ LocallyOfFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.rationalFiberToSpecRat s) ∧ QuasiCompact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.rationalFiberToSpecRat s)

end

end Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ResolutionOverIntegersInputsSupplement
