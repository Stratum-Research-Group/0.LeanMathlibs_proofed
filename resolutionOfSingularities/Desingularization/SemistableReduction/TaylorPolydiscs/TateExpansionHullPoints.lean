import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.SupNormStabilizingPoint
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs

theorem tateExpansionHullPoints_of_fiberSystemBaseChangeVolume {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (hvol : UniversalPolydiscFiberBaseChangeAndVolume k p) : TateExpansionHullPoints k := by
  intro L P _ _ _ _ _ m B y η Ψ hBig hR hF H
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hBig.sph
  refine ⟨isFiberSystem_expansion H hF, fun r c h => supNorm_sum_smul_eq_sum_smul_expansion H c h, fun b hb => ?_, fun g hg hfix => ?_,
    fun Q _ _ _ i hi Ψ' hΨ' => exists_tateExpansionHull_map_of_isIsometric H Q i hi Ψ' hΨ'⟩
  · obtain ⟨g, hg, hgη⟩ := exists_algEquiv_apply_eq_evalAt_expansion hL hBig hF H hb
    obtain ⟨hfib, hgh⟩ := isFiberSystem_translateAlgHom_and_isSupNormStabilizing hvol hBig hR hF H hb g hg hgη
    exact ⟨g, translateAlgHom H.ex H.restr b hb, hgh, hgη, fun h => rfl, hfib⟩
  · constructor
    · rintro ⟨b, hb, hgη⟩
      exact (isFiberSystem_translateAlgHom_and_isSupNormStabilizing hvol hBig hR hF H hb g hg hgη).2
    · intro hgh
      exact exists_point_of_isSupNormStabilizing H hF hgh

end Desingularization.SemistableReduction.UniversalPolydiscs
