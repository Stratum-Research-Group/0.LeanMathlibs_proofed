import Desingularization.SemistableReduction.SeriesFamilies.CodimDimensionRankBound
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.TranscendenceDegreeRank
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLeDimAddRank_of_trdegResidueEqEffPlusRank (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) (hTrdegResidueEqEffPlusRank : BallPresentations.TrdegResidueEqEffPlusRank k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CodimLeDimAddRank k := by
  intro A w hw
  obtain ⟨hwR, hw1, R, hRX, hwc⟩ := hw
  obtain ⟨l, hl⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.TranscendenceDegree.exists_isPresentationWordAt A.c hRX
  have hmod : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
  have hopen : Desingularization.LogRegularModels.IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => by
    obtain ⟨B, hB, _, hRB, hs⟩ := A.F.inv R hR
    exact ⟨B, hB, hRB, hs⟩⟩
  obtain ⟨⟨η, hη, _⟩, hη2⟩ :=
    hGaussPointUnique A.K A.j A.F A.F.X A.F.X A.c hmod hopen A.F.inv w ⟨hwR, hw1, R, hRX, hwc⟩
  obtain ⟨_, _, ξ, hξX, hξc⟩ := (hη2 η hη).1
  have htr : Algebra.trdeg k A.K ≤ ((0 + (A.effectiveDim + A.rank) : ℕ) : Cardinal) := by
    rw [TranscendenceDegree.trdeg_eq_eff_add_rank hTrdegResidueEqEffPlusRank A.F (TranscendenceDegree.exists_trdeg_eq_natCast_of_one_mem A.F hwR hw1), zero_add]
    rfl
  exact ⟨R, hRX, hwc, l, hl, η, hη, ξ, hξX, hξc, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    htr, fun i => Fin.elim0 i, TranscendenceDegree.leadingCoeffsAlgIndep_fin_zero _ _ _⟩

end Desingularization.SemistableReduction.BallFamilies
