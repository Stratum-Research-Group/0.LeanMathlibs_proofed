import Desingularization.SemistableReduction.PolydiscInvariance.RadiusBox
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.idealNorm_boundaryIdeal_pos (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {η : A.Point} (hη : η ∈ A.F.tube A.space) : 0 < A.idealNorm A.F.π η := by
  obtain ⟨hmod, hq⟩ := hL.model.self A.F
  have hop : Desingularization.LogRegularModels.IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hL.var.pt A.F.var hR⟩
  exact hL.model.pos hmod hop hq.1 hq.2.2 hη

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.radiusBox {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} (η : A.Point) (N : ι → ℕ) : Set (ι → ℝ) :=
  {c | ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.isClosed_radiusBox {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} (η : A.Point) (N : ι → ℕ) : IsClosed (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.radiusBox η N) := by
  have e : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.radiusBox η N = ⋂ a, ({c : ι → ℝ | A.idealNorm A.F.π η ^ N a ≤ c a} ∩ {c | c a ≤ 1}) := by
    ext c
    simp only [_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.radiusBox, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff]
  rw [e]
  exact isClosed_iInter fun a => (isClosed_le continuous_const (continuous_apply a)).inter
    (isClosed_le (continuous_apply a) continuous_const)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.pos_of_mem_radiusBox (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} {η : A.Point} (hη : η ∈ A.F.tube A.space) (N : ι → ℕ) :
    ∀ c ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.radiusBox η N, ∀ a, 0 < c a :=
  fun c hc a => lt_of_lt_of_le (pow_pos (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.idealNorm_boundaryIdeal_pos hL A hη) _) (hc a).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.continuousOn_idealNorm_radiusBox (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k) (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (η : A.Point) (hη : η ∈ A.F.tube A.space) (ζ : (ι → ℝ) → B.Point)
    (hG : ∀ c ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.radiusBox η N, IsGaussExtension i v c η (ζ c)) (J : Desingularization.LogRegularModels.IdealSheaf k B.K) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal B.space J) :
    ContinuousOn (fun c => B.idealNorm J (ζ c)) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.radiusBox η N) := by
  refine continuousOn_idealNorm_of_isGaussExtension hL.base hL.valuation_point B.F.var hJ (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.isClosed_radiusBox η N) (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.GaussNormsContinuousAndCentersFinite.pos_of_mem_radiusBox hL hη N) hG fun c hc => ?_
  exact ((hGC A B i ι v N hcube).2 η (ζ c) c hη hc (hG c hc)).1.2.2

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
