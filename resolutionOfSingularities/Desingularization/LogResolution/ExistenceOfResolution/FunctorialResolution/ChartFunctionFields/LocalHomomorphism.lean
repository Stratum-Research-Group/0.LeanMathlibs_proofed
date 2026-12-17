import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.FunctionFieldMaps
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VarietyValuativeSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.LocalHomomorphism
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  (A : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) {S : Scheme.{u}} [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
  (MA : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (Spec (CommRingCat.of A)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.isLocalHom_functionFieldHom : IsLocalHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.functionFieldHom A M MA).hom := by
  refine ⟨fun a ha => ?_⟩
  by_cases h0 : a = 0
  · subst h0
    rw [map_zero] at ha
    exact absurd ha not_isUnit_zero
  · exact isUnit_iff_ne_zero.2 h0

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.LocalHomomorphism
