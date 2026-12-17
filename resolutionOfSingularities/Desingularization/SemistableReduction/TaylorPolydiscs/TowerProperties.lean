import Desingularization.SemistableReduction.TaylorPolydiscs.TowerFiberPointCount
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem towerProperties {p : ℕ} [Fact p.Prime] : TowerProperties.{u} p := by
  intro j P _ _ _ hP r w hw
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hP.sph
  have htp := towerProperties_of_isArtinSchreierTower hw
  refine ⟨isQuotient_of_towerProperties htp, fun g hg => supNorm_subst_eq_of_towerProperties htp g hg,
    fun r' w' hw' => isArtinSchreierTower_subst hw hw', ?_⟩
  intro Q _ _ _ i hi
  have hwQ := isArtinSchreierTower_map hi hw
  refine ⟨hwQ, fun z => encard_fiberPoints_le_pow hwQ z, fun _ z hz => ?_⟩
  have : CharP Q p := charP_of_injective_ringHom i.injective p
  exact encard_fiberPoints_eq_pow hwQ z hz

end Desingularization.SemistableReduction.UniversalPolydiscs
