import Desingularization.SemistableReduction.CubeCharts.InvariantBallDirection
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CubeModelRadii
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CubeOfNonInvariantUnderUnitBall
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.of_directionConclusionOfInvariantBall (n : ℕ) (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hFC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k)
    (hQ : BallFamilies.CubePointLiesOverUniquePoint k) (hG : GaussExtensionProperties k) (hR : RegularChartLogCoordCorrespondence k) (hCC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentersOnCubesAndBlowups k) (hMA : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealOfPreservedIdeal k) (hTK : PreservedByTorusOfBasisTori k)
    (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (hNormalizeLocalRingTrans : NormalizeLocalRingTrans k) (hVA : VarsMapAppend k) (hCancel : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp k)
    (hDirectionInvariantBall : DirectionConclusionOfInvariantBall k n) (hDirectionNotInvariantBall : DirectionConclusionOfNotInvariantBall k n) (hAS : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeTranslationData k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel k n := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hn hIn hNS X
  obtain ⟨j', F', c', pp, hcube⟩ := hFL.cubeEx A₀ (ExistsCubeModel.RationalFunctionField A₀.K (X.Γ × ι))
    (ExistsCubeModel.constantsEmbedding (k := k) (K := A₀.K) (X.Γ × ι)) (X.Γ × ι) (ExistsCubeModel.indeterminate (X.Γ × ι)) (fun _ => 1)
    (fun _ => one_pos) (ExistsCubeModel.algebraicIndependent_indeterminate _) (ExistsCubeModel.adjoin_constantsEmbedding_indeterminate_eq_top _)
  obtain ⟨η₁, hg₁, -⟩ := hG.ex (ExistsCubeModel.constantsEmbedding (k := k) (K := A₀.K) (X.Γ × ι)) (ExistsCubeModel.indeterminate (X.Γ × ι))
    (fun a => X.r a.1 a.2) η ⟨ExistsCubeModel.algebraicIndependent_indeterminate _, ExistsCubeModel.adjoin_constantsEmbedding_indeterminate_eq_top _⟩ (ExistsCubeModel.isFrac_of_mem_variety A₀.F hIn.mem.1.1)
    (fun a => lt_trans (Real.exp_pos _) (hIn.rng _ (X.cell a.1).1 a.2).1)
  have hD := hAS A₀ Ac ι ic μ η Ξ J₀ Q hIn hNS X ⟨_, j', F', c', pp⟩ _ _ η₁ hcube hg₁
  exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.exists_radii_isCubeModel_of_isGaussExtension hL hC hFC hFL hQ hG hR hCC hMA hTK hGC hNormalizeLocalRingTrans hVA hCancel hDirectionInvariantBall hDirectionNotInvariantBall hn hIn X _ _ η₁
    hcube hg₁ hD (fun K' _ _ j w hw => ⟨ExistsCubeModel.liftAlgHom j w hw, ExistsCubeModel.liftAlgHom_constantsEmbedding j w hw, ExistsCubeModel.liftAlgHom_indeterminate j w hw⟩)
end Desingularization.SemistableReduction.CubeTranslations
