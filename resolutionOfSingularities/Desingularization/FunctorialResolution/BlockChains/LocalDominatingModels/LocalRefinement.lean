import Desingularization.SemistableReduction.LocalDominatingModels.LocalRefinement
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.ExtensionByVariable
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes.LogNorm
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.localRefinementUpToDim (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCubeSystem k) (h0 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CodimLeDimAddRank k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AbhyankarInequalityForAllFrames k)
    (h2 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchOnSliceForAllFrames k) (h3 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsPatchingFamilyOfLowerCodim k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim k) (h5 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRefinementOfSmallerCodim k) (n : ℕ) (h6 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.HasLocalDominatingModelsUpToDim k n)
    (h7 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalRadiusModelUpToDim k n) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalRefinementUpToDim k n := by
  intro A hA
  obtain ⟨Y, e⟩ := hS A
  have hY : (Y.A ∅).effectiveDim ≤ n := e ▸ hA
  have H := GermFamilies.GermFamily.weakRelativeExtensionOfInduction (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.germFamilyOfDimLE L Fm C h0 n)
    (fun X => ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.existsPatchGluing L Fm C X.1, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.existsPatchOnSlice L Fm C X.1 h2, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.abhyankarInequality L Fm C X.1 h1⟩)
    (fun X => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus_localCubeCondition L Fm C X.1 n h7 X.2)
    (fun X m hc hl i => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.existsPatchingFamily L Fm C X.1 h3 m hc (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.lower_frame_of_lower L Fm C h0 n hS X hl) i)
    (fun X m hc hl => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus_extensionByVariable L Fm C X.1 h4 m hc (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.lower_frame_of_lower L Fm C h0 n hS X hl))
    (fun X m hc hs => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.hasLocalDominatingModels L Fm C X.1 n h6 X.2 m hc
      (by simpa [Desingularization.Patching.cubeVariables] using _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.smaller_frame_of_smaller L Fm C h0 n hS X hs (Desingularization.Patching.cubeVariables 0)))
    (fun X m hc hs => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.pointwiseCalculus_independentValuesInterior L Fm C X.1 h5 m hc (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.smaller_frame_of_smaller L Fm C h0 n hS X hs))
    ⟨Y, hY⟩
  exact e ▸ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.localRefinement_frame_empty L Fm C h0 n ⟨Y, hY⟩ H

end Desingularization.SemistableReduction.Cubes
