import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.IntegralClosureIdealNorms
import Desingularization.SemistableReduction.PolydiscInvariance.CubeCentersAndBlowups
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def CubeGaussPoints.GaussPointIsGaussExtension : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ z ∈ B.F.tube B.space, ∀ w η ζ, IsRestriction i z w → A.c.IsGaussPoint w η → B.c.IsGaussPoint z ζ →
    IsGaussExtension i v (fun a => z.v (v a)) η ζ

theorem cubeGaussPoints_of_gaussPointIsGaussExtension (hL : Cubes.LocalAlgebraInputs k) (hF : Cubes.CubeTorusBallProperties k) (hFc : Cubes.FamilyResults k) (hC : Cubes.NormCalculus k) (hWeightedBoundProperties : WeightedBoundProperties k)
    (hGE : GaussExtensionProperties k) (hW : BallFamilies.CubeWordsLift k) (hH : StableIdealHomogeneousComponents k) (h1 : CubeGaussPoints.GaussPointIsGaussExtension k) : CubeGaussPoints k := by
  intro A B i ι _ v N hc
  refine ⟨h1 A B i ι v N hc, fun η ζ c hη hcb hG => ?_⟩
  have hζt := (CubeGaussPoints.isGaussExtension_mem_tube_and_center hL hGE A B i ι v N hc η ζ c hη hcb hG).1
  exact ⟨hζt, fun hisG => CubeGaussPoints.isGaussPoint_of_isGaussExtension hL hFc hWeightedBoundProperties hGE hW A B i ι v N hc η ζ c hη hcb hG hisG,
    fun s hs hSA => CubeGaussPoints.isInvariantUnderUnitBall_pullAlong_of_isCube hL hF hC hH A B i ι v N hc s hs η ζ hζt hG.1 hSA⟩

end Desingularization.SemistableReduction.CubeTranslations
