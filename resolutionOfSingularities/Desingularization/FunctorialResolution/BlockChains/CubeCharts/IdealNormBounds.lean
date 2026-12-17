import Desingularization.SemistableReduction.CubeCharts.IdealNormBounds
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.GaussExtensionUniqueness
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecompositionExists.exists_isBoundedOnPolydisc_of_isGaussPoint (hWeightedBoundProperties : WeightedBoundProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : CoeffSpanProperties k) {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K}
    (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hvar : Desingularization.LogRegularModels.IsNormalVariety V) (hinv : F.G.IsCoveredByInvariantCharts V) {w η : Desingularization.LogRegularModels.SeminormPoint k K} (h : c.IsGaussPoint w η) :
    ∃ R ∈ V, w.HasCenter R ∧ R ≤ η.R ∧ η.R ∈ V ∧ ∃ l, c.IsPresentationWordAt R l ∧ PreservesCoeffs (composeList l).τ R ∧
      ∀ f ∈ R, IsBoundedOnPolydisc w (fun _ => 1) ((composeList l).τ f) (η.v f) := by
  obtain ⟨R, hR, hcen, hle, hηR, l, hl, heq⟩ := h
  have hkeep : PreservesCoeffs (composeList l).τ R := hSA.word_keeps l R.zero_mem
    (fun p hp => (hCh.mapsCoeffsInto_of_isMember c hvar hinv hR ((hCh.word_ok c hR hl).1 p hp)).1)
  refine ⟨R, hR, hcen, hle, hηR, l, hl, hkeep, fun f hf => ?_⟩
  have b1 := hWeightedBoundProperties.keeps hcen (fun _ => ⟨zero_le_one, le_rfl⟩) (hkeep f hf)
  exact (hWeightedBoundProperties.gauss_iff b1).1 (le_of_eq (heq f hf).symm)

end
end Desingularization.SemistableReduction.CubeTranslations.CellDecompositionExists
