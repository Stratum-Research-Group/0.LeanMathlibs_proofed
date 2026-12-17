import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.PrincipalizationOfFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.SeparatingIdealsOfLogAbsLevels
namespace Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization
open Set Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.Patching.UniformizationData.SeenByAllFunctions Desingularization.Patching.UniformizationData.SeeingModels

def HasJoinAtBase (G : Desingularization.Patching.UniformizationData) : Prop := ∀ (K : Set (G.L 0)), Desingularization.Patching.UniformizationData.IsSaturated K → ∀ (ψ : G.QFunction 0) (x y : ℝ) (J : G.LogFunctionIndex 0)
  (s t : G.Str 0), x < y → Desingularization.Patching.UniformizationData.sublevel K ψ y ⊆ G.See s (G.mul J (G.mul ψ.num ψ.den)) →
  Desingularization.Patching.UniformizationData.superlevel K ψ x ⊆ G.See t (G.mul J (G.mul ψ.num ψ.den)) ∩ G.See t (G.idl s) →
  ∃ (x' y' : ℝ) (r : G.Str 0), x < x' ∧ x' < y' ∧ y' < y ∧
    Desingularization.Patching.UniformizationData.superlevel K ψ x ⊆ G.See r (G.mul J (G.mul ψ.num ψ.den)) ∧ Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel K ψ x') ψ x ⊆ Desingularization.Patching.UniformizationData.equivLocus r s ∧ Desingularization.Patching.UniformizationData.superlevel K ψ y' ⊆ Desingularization.Patching.UniformizationData.equivLocus r t

end Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization
