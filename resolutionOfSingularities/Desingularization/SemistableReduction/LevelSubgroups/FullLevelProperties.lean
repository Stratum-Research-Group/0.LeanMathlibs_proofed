import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.OriginFixingPolydiscAutomorphisms
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.OriginFixingAutomorphism

theorem fullLevelProperties_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : UniversalPolydiscs.TowerProperties.{u} p) : FullLevelProperties k p := by
  intro K P _ _ _ _ _ v η n t s j hj _ _ _ Y
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete Y.T.big.sph
  have : CompleteSpace Y.P₀ := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete Y.big₀.sph
  have hw0 : UniversalPolydiscs.IsAutFixingOrigin Y.w₀ := by
    obtain ⟨r, hr⟩ := Y.st₀.tow
    exact isAutFixingOrigin_of_injective_on_openPolydisc hT ⟨Y.big₀.ac, Y.big₀.sph, Y.big₀.onto⟩ hr fun a a' ha ha' h =>
      (show Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ a = a' from (Y.st₀.sep a a' ha ha').1 h).2
  have hw : UniversalPolydiscs.IsAutFixingOrigin Y.w := by
    obtain ⟨r, hr⟩ := Y.st.tow
    exact isAutFixingOrigin_of_injective_on_openPolydisc hT ⟨Y.T.big.ac, Y.T.big.sph, Y.T.big.onto⟩ hr fun a a' ha ha' h =>
      (show Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ a = a' from (Y.st.sep a a' ha ha').1 h).2
  refine ⟨?_, hw0.1, hw.1⟩
  rw [Y.Kj_eq]
  refine sup_eq_left.mpr (Subfield.closure_le.mpr ?_)
  rintro x ⟨f, g, hfg, rfl⟩
  have hfB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) := (Y.O_eq f).1 f.2
  have hgB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := isBdd_of_isBdd_extendVars hj (hfg ▸ hfB)
  obtain ⟨g', hg', rfl⟩ := exists_isBdd_eq_subst_of_isAutFixingOrigin hw0 hgB
  exact Y.K'_O f g' hg' hfg

end Desingularization.SemistableReduction.AnalyticFrames
