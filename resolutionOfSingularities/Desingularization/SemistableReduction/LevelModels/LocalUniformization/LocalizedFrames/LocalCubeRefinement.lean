import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.AddedVariableExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.RelativeExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogNorm
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem extensionPropertyOfDimLe_of_localCubeRefinement (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hS : ExistsCubeSystem vk) (h0 : HasCodimDimAddRank vk) (h1 : AbhyankarInequalityForAllFrames vk)
    (h2 : PatchingAlongSliceForAllFrames vk) (h3 : PatchingForFamiliesOfCodim vk) (h4 : ExistsCubeModelOfBallRadiusOfCodim vk) (h5 : ExistsNearbyBoundingIdealOfRankOfCodim vk) (n : ℕ) (h6 : ExistsBoundingIdealNearClassOfDimLe vk n)
    (h7 : LocalCubeRefinementOfDimLe vk n) : ExtensionPropertyOfDimLe vk n := by
  intro A hA
  obtain ⟨Y, e⟩ := hS A
  have hY : (Y.A ∅).degreeZeroTrdeg ≤ n := e ▸ hA
  have H := ValuationSpaceFamilies.FamilyOfValuationSpaces.relativeExtensionOfInduction (familyOfDimLE L Fm C h0 n)
    (fun X => ⟨patchingGlue L Fm C X.1, patchingAlongSlice L Fm C X.1 h2, abhyankarInequality L Fm C X.1 h1⟩)
    (fun X => toPointwiseModelSystem_locallyCoversCube L Fm C X.1 n h7 X.2)
    (fun X m hc hl i => toPointwiseModelSystem_hasCompatibleDominations L Fm C X.1 h3 m hc (frame_lower_of_lower L Fm C h0 n hS X hl) i)
    (fun X m hc hl => toPointwiseModelSystem_existsExtensionToAddedVariable L Fm C X.1 h4 m hc (frame_lower_of_lower L Fm C h0 n hS X hl))
    (fun X m hc hs => toPointwiseModelSystem_hasLocalCharts L Fm C X.1 n h6 X.2 m hc
      (by simpa [ValuationSpaceFamilies.cubeVariables] using frame_smaller_of_smaller L Fm C h0 n hS X hs (ValuationSpaceFamilies.cubeVariables 0)))
    (fun X m hc hs => toPointwiseModelSystem_refinesOnHighRankLocus L Fm C X.1 h5 m hc (frame_smaller_of_smaller L Fm C h0 n hS X hs))
    ⟨Y, hY⟩
  exact e ▸ extensionProperty_frame_empty L Fm C h0 n ⟨Y, hY⟩ H

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
