import Desingularization.SemistableReduction.PolydiscInvariance.CubeGaussPoints
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeCentersAndBlowups
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.IntegralClosureIdealNorms
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

namespace CubeGaussPoints
def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.GaussPointIsGaussExtension : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ z ∈ B.F.tube B.space, ∀ w η ζ, IsRestriction i z w → A.c.IsGaussPoint w η → B.c.IsGaussPoint z ζ →
    IsGaussExtension i v (fun a => z.v (v a)) η ζ
end CubeGaussPoints

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.cubeGaussPoints_of_gaussPointIsGaussExtension (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hFc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hWeightedBoundProperties : WeightedBoundProperties k)
    (hGE : GaussExtensionProperties k) (hW : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeWordsLift k) (hH : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealHomogeneousComponents k) (h1 : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.GaussPointIsGaussExtension k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k := by
  intro A B i ι _ v N hc
  refine ⟨h1 A B i ι v N hc, fun η ζ c hη hcb hG => ?_⟩
  have hζt := (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isGaussExtension_mem_tube_and_center hL hGE A B i ι v N hc η ζ c hη hcb hG).1
  exact ⟨hζt, fun hisG => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isGaussPoint_of_isGaussExtension hL hFc hWeightedBoundProperties hGE hW A B i ι v N hc η ζ c hη hcb hG hisG,
    fun s hs hSA => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isInvariantUnderUnitBall_pullAlong_of_isCube hL hF hC hH A B i ι v N hc s hs η ζ hζt hG.1 hSA⟩

end Desingularization.SemistableReduction.CubeTranslations
