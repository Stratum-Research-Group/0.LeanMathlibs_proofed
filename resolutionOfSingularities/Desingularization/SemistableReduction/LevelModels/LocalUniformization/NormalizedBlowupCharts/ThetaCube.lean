import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.ThetaForCubeExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.NoMonomialPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsThetaCube_of_coordinateTranslationDataExists (n : ℕ) (hL : CubeTowers.AlgebraicLemmas vk) (hFL : CubeTowers.CubeFamilyProperties vk) (hFC : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk)
    (hQ : BallFamilies.CubePointLiesOverUniquePoint vk) (hG : GaussExtensionProperties vk) (hR : SemistableChartLogCoordinates vk) (hCC : CenterMemSpecNormalizationOnCubeAndBlowup vk) (hMA : PreservedIdealFromStableIdeal vk) (hTK : TorusMapsCoeffsIntoOfBasisTori vk)
    (hGC : GaussPointsOfCubes vk) (hLocalNormAdjoin : LocalRingOfNormalizationAdjoinUnion vk) (hVA : PurelyTranscendentalAppend (k := k)) (hCancel : CubeTowers.IsCubeOfComp vk)
    (hDirBallInvariant : DirectionConclusionOfBallInvariant vk n) (hDirNotBallInvariant : DirectionConclusionOfNotBallInvariant vk n) (hAS : CoordinateTranslationDataExists vk) : ExistsThetaCube vk n := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hn hIn hNS X
  obtain ⟨j', F', c', pp, hcube⟩ := hFL.cubeEx A₀ (ExistsThetaCube.RationalFunctionField A₀.K (X.Γ × ι))
    (ExistsThetaCube.constantsAlgHom (k := k) (K := A₀.K) (X.Γ × ι)) (X.Γ × ι) (ExistsThetaCube.indeterminate (X.Γ × ι)) (fun _ => 1)
    (fun _ => one_pos) (ExistsThetaCube.algebraicIndependent_X _) (ExistsThetaCube.adjoin_constants_union_X_eq_top _)
  obtain ⟨η₁, hg₁, -⟩ := hG.ex (ExistsThetaCube.constantsAlgHom (k := k) (K := A₀.K) (X.Γ × ι)) (ExistsThetaCube.indeterminate (X.Γ × ι))
    (fun a => X.r a.1 a.2) η ⟨ExistsThetaCube.algebraicIndependent_X _, ExistsThetaCube.adjoin_constants_union_X_eq_top _⟩ (ExistsThetaCube.isFractionSubalgebra_of_mem_variety A₀.F hIn.mem.1.1)
    (fun a => lt_trans (Real.exp_pos _) (hIn.rng _ (X.cell a.1).1 a.2).1)
  have hD := hAS A₀ Ac ι ic μ η Ξ J₀ Q hIn hNS X ⟨_, j', F', c', pp⟩ _ _ η₁ hcube hg₁
  exact ExistsThetaCube.exists_theta_for_cube_extensions hL hC hFC hFL hQ hG hR hCC hMA hTK hGC hLocalNormAdjoin hVA hCancel hDirBallInvariant hDirNotBallInvariant hn hIn X _ _ η₁
    hcube hg₁ hD (fun K' _ _ j w hw => ⟨ExistsThetaCube.lift j w hw, ExistsThetaCube.lift_constantsAlgHom j w hw, ExistsThetaCube.lift_X j w hw⟩)
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
