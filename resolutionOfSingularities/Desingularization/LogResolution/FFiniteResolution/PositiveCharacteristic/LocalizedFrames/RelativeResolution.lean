import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PointwiseCalculusOfCubeCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RelativeExtensionOnWall
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.RelativeExtensionInduction
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasRelativeResolutionOfEffectiveDimLE (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hS : ExistsCubeSystem k) (h0 : HasCodimLEEffectiveDimAddRank k) (h1 : RankLEForAll k)
    (h2 : PrincipalSliceForAll k) (h3 : PrincipalFamilyOfLowerCodim k) (h4 : SliceConditionOfLowerCodim k) (h5 : StrictDecreaseOfSmallerCodim k) (n : ℕ) (h6 : HasChartsOfEffectiveDimLE k n)
    (h7 : HasLocalCubeCoveringOfDimLE k n) (h8 : ResolutionOfRankSuccResolution k) : HasRelativeResolutionOfEffectiveDimLE k n := by
  intro A hA
  obtain ⟨Y, e⟩ := hS A
  have hY : (Y.A ∅).effectiveDim ≤ n := e ▸ hA
  have H := CubeVariables.FrameFamily.relativeExtensionInductionPrinciple (boundedDimSystems L Fm C h0 n)
    (fun X => ⟨principalGlue_gluedPoints L Fm C X.1, principalSlice_gluedPoints L Fm C X.1 h2, rankLE_gluedPoints L Fm C X.1 h1⟩)
    (fun X hA => toPointwiseCalculus_localCubeCharts L Fm C X.1 n h7 X.2 hA)
    (fun X m hc hl i => principalFamily_gluedPoints L Fm C X.1 h3 m hc (lower_frame_of_lower_glued L Fm C h0 n hS X hl) i)
    (fun X m hc hl => toPointwiseCalculus_interpolationAlongAdjoinedVariable L Fm C X.1 h4 m hc (lower_frame_of_lower_glued L Fm C h0 n hS X hl))
    (fun X m hA hc hs => hasCharts_gluedPoints L Fm C X.1 n h6 X.2 hA m hc
      (by simpa [CubeVariables.cubeVariables] using smaller_frame_of_smaller_glued L Fm C h0 n hS X hs (CubeVariables.cubeVariables 0)))
    (fun X m hc hs => strictDecrease_gluedPoints L Fm C X.1 h5 m hc (smaller_frame_of_smaller_glued L Fm C h0 n hS X hs))
    (relativeExtensionOfIrrationalWall_boundedDimSystems L Fm C h0 n hS h8) ⟨Y, hY⟩
  exact e ▸ relativeResolution_frame_empty_of_glued L Fm C h0 n ⟨Y, hY⟩ H

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
