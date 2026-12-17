import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GaussPointModelRadii
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.ThetaCubeFromCells
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem thetaCubeExists_of_cubeCoordinateDataExists (n : ℕ) (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFL : BallAppending.FamilyProperties k) (hFC : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k)
    (hQ : BallFamilies.ExistsUniqueCenterOfMemMonomialCube k) (hG : GaussExtensionProperties k) (hR : RegularChartLogCoord k) (hCC : CentersOnCubesAndBlowups k) (hMA : ExistsStableIdealOfDominatedBlowupChartPoint k) (hTK : TorusPreservesSpanOfWeightBasis k)
    (hGC : GaussPointsOfCubes k) (hLocalNormAdjoin : LocalRingOfNormalizationAdjoinTrans k) (hVA : IndependentVarsAppend k) (hCancel : BallAppending.CubeCancellation k)
    (hDirectionConclusion : DirectionConclusionOfBallInvariant k n) (hGaussExtInvariantUnderBall : GaussExtensionInvariantUnderBall k) (hAS : CubeCoordinateDataExists k) : ThetaCubeExists k n := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hn hIn hNS X
  obtain ⟨j', F', c', pp, hcube⟩ := hFL.cubeEx A₀ (ThetaCubeExists.MvRationalFunctionField A₀.K (X.Γ × ι))
    (ThetaCubeExists.constantsEmbedding (k := k) (K := A₀.K) (X.Γ × ι)) (X.Γ × ι) (ThetaCubeExists.var (X.Γ × ι)) (fun _ => 1)
    (fun _ => one_pos) (ThetaCubeExists.algebraicIndependent_var _) (ThetaCubeExists.adjoin_constantsEmbedding_union_var_eq_top _)
  obtain ⟨η₁, hg₁, -⟩ := hG.ex (ThetaCubeExists.constantsEmbedding (k := k) (K := A₀.K) (X.Γ × ι)) (ThetaCubeExists.var (X.Γ × ι))
    (fun a => X.r a.1 a.2) η ⟨ThetaCubeExists.algebraicIndependent_var _, ThetaCubeExists.adjoin_constantsEmbedding_union_var_eq_top _⟩ (ThetaCubeExists.isFrac_of_mem_space A₀.F hIn.mem.1.1)
    (fun a => lt_trans (Real.exp_pos _) (hIn.rng _ (X.cell a.1).1 a.2).1)
  have hD := hAS A₀ Ac ι ic μ η Ξ J₀ Q hIn hNS X ⟨_, j', F', c', pp⟩ _ _ η₁ hcube hg₁
  exact ThetaCubeExists.exists_radii_gaussPointModel_of_isCube hL hC hFC hFL hQ hG hR hCC hMA hTK hGC hLocalNormAdjoin hVA hCancel hDirectionConclusion hGaussExtInvariantUnderBall hn hIn X _ _ η₁
    hcube hg₁ hD (fun K' _ _ j w hw => ⟨ThetaCubeExists.lift j w hw, ThetaCubeExists.lift_constantsEmbedding j w hw, ThetaCubeExists.lift_var j w hw⟩)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
