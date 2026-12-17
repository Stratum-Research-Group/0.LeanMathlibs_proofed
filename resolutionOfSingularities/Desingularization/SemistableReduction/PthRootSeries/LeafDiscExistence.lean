import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PthRootSeries.UniversalLeafOfTowerMap
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.ArtinSchreierDiscs.ArtinSchreierLeafTower Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem leafDiscExists_of_universalSolution_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA : ArtinSchreierUniversalSolutionRecentred k p) (hTL : TowerProperties.{u} p) : LeafDiscExists k p := by
  intro j P _ _ _ T β β' i lam U hP hlam hββ hJ hFO _ hU hline
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hβ' : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β' m) := fun m => (hββ m).1
  have hββ' : ∀ m, β m = subst (T.levelCoords p T.r) (β' m) := fun m => (hββ m).2
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m) := fun m => by
    rw [hββ' m]
    obtain ⟨C, hC⟩ := hβ' m
    refine ⟨max C 0, fun I => ?_⟩
    have hW0 : ∀ l, constantCoeff (T.levelCoords p T.r l) = 0 := constantCoeff_levelCoords hp T T.r
    exact Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution.norm_coeff_subst_le hW0 (coeffsNormLeOne_levelCoords hp T T.r) (le_max_right _ _)
      (fun I => (hC I).trans (le_max_left _ _)) I
  obtain ⟨u, A, hG⟩ := exists_isUniversalLeafOnDisc_towerMap hA hTL hP T hβ' hββ' hβ hJ hFO hlam hU hline T.r 0 (by omega)
  have hL := isLeafDisc_of_isUniversalLeafOnDisc (fun m => constantCoeff_towerMap hp T T.r 0 m) (fun m => (hU m).2) hG
  obtain ⟨d, hd, hvd, hdv⟩ := exists_subst_inverse_levelMap (p := p) T 0
  have hL' := isLeafDisc_subst_of_subst_inverse (fun m => constantCoeff_levelMap T 0 m) (fun m => coeffsNormLeOne_levelMap T 0 m) (fun m => (hd m).2)
    (fun m => (hd m).1) hvd hdv hL
  have hW : T.levelCoords p T.r = fun m => subst (T.v 0) (towerMap p T 0 T.r m) := by
    funext m
    have := levelCoords_add_eq_subst_towerMap hp T T.r 0 m
    rw [Nat.zero_add] at this
    exact this
  exact ⟨_, _, hW ▸ hL'⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs
