import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.ExtensionByVariable
import Desingularization.SemistableReduction.Patching.RelativeExtensionByInduction
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem localRefinementUpToDim (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (C : NormCalculus k) (hS : ExistsCubeSystem k) (h0 : CodimLeDimAddRank k) (h1 : AbhyankarInequalityForAllFrames k)
    (h2 : ExistsPatchOnSliceForAllFrames k) (h3 : ExistsPatchingFamilyOfLowerCodim k) (h4 : ExistsModelOnAnnulusOfLowerCodim k) (h5 : ExistsRefinementOfSmallerCodim k) (n : ℕ) (h6 : HasLocalDominatingModelsUpToDim k n)
    (h7 : ExistsLocalRadiusModelUpToDim k n) : LocalRefinementUpToDim k n := by
  intro A hA
  obtain ⟨Y, e⟩ := hS A
  have hY : (Y.A ∅).effectiveDim ≤ n := e ▸ hA
  have H := GermFamilies.GermFamily.weakRelativeExtensionOfInduction (germFamilyOfDimLE L Fm C h0 n)
    (fun X => ⟨existsPatchGluing L Fm C X.1, existsPatchOnSlice L Fm C X.1 h2, abhyankarInequality L Fm C X.1 h1⟩)
    (fun X => pointwiseCalculus_localCubeCondition L Fm C X.1 n h7 X.2)
    (fun X m hc hl i => existsPatchingFamily L Fm C X.1 h3 m hc (lower_frame_of_lower L Fm C h0 n hS X hl) i)
    (fun X m hc hl => pointwiseCalculus_extensionByVariable L Fm C X.1 h4 m hc (lower_frame_of_lower L Fm C h0 n hS X hl))
    (fun X m hc hs => hasLocalDominatingModels L Fm C X.1 n h6 X.2 m hc
      (by simpa [Desingularization.Patching.cubeVariables] using smaller_frame_of_smaller L Fm C h0 n hS X hs (Desingularization.Patching.cubeVariables 0)))
    (fun X m hc hs => pointwiseCalculus_independentValuesInterior L Fm C X.1 h5 m hc (smaller_frame_of_smaller L Fm C h0 n hS X hs))
    ⟨Y, hY⟩
  exact e ▸ localRefinement_frame_empty L Fm C h0 n ⟨Y, hY⟩ H

end Desingularization.SemistableReduction.Cubes
