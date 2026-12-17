import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.IdealNormIntegralClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CubeChartCenters
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def GaussPointsOfCubes.GaussPointIsGaussExtension : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ z ∈ B.F.tube B.space, ∀ w η ζ, IsRestriction i z w → A.c.IsGaussPoint w η → B.c.IsGaussPoint z ζ →
    IsGaussExtension i v (fun a => z.v (v a)) η ζ

theorem gaussPointsOfCubes_of_gaussPointIsGaussExtension (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyProperties k) (hFc : BallAppending.FamilyHypotheses k) (hC : BallAppending.OrderCalculus k) (hGaussBoundRules : GaussBoundRules k)
    (hGE : GaussExtensionProperties k) (hW : BallFamilies.CubeWordsExist k) (hH : HomogeneousComponentsOfStableIdeal k) (h1 : GaussPointsOfCubes.GaussPointIsGaussExtension k) : GaussPointsOfCubes k := by
  intro A B i ι _ v N hc
  refine ⟨h1 A B i ι v N hc, fun η ζ c hη hcb hG => ?_⟩
  have hζt := (GaussPointsOfCubes.mem_tube_and_exists_center_of_isGaussExtension hL hGE A B i ι v N hc η ζ c hη hcb hG).1
  refine ⟨hζt, ?_, ?_⟩
  · intro hisG
    exact GaussPointsOfCubes.isGaussPoint_of_isGaussExtension hL hFc hGaussBoundRules hGE hW A B i ι v N hc η ζ c hη hcb hG hisG
  · intro s hs hSA
    exact GaussPointsOfCubes.isInvariantUnderUnitBall_pullbackIdeal_of_isCube hL hF hC hH A B i ι v N hc s hs η ζ hζt hG.1 hSA

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
