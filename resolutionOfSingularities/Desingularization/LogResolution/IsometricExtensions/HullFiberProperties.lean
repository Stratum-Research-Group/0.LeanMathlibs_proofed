import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.IsometricExtensions.SupNormPreservingTranslation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem hullFiberProperties_of_smallEmbeddingExtendsToRingEquiv {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (hvol : FiberSystemBaseChangeAndVolume k p) : HullFiberProperties k := by
  intro L P _ _ _ _ _ m B y η Ψ hBig hR hF hSm H
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hBig.sph
  refine ⟨isFiberSystem_expansion H hF, fun r c h => supNorm_sum_smul_eq_supNorm_sum_smul_expansion H c h, fun b hb => ?_, fun g hg hfix => ?_,
    fun Q _ _ _ i hi Ψ' hΨ' => exists_hull_map_of_isIsometric H Q i hi Ψ' hΨ'⟩
  · obtain ⟨g, hg, hgη⟩ := exists_trivialOnGraded_apply_eq_evalTsum hL hBig hF H hb
    obtain ⟨hfib, hgh⟩ := isFiberSystem_comp_and_fixesAndPreservesSupNorm hvol hBig hR hF hSm H hb g hg hgη
    exact ⟨g, translateAlgHom H.ex H.restr b hb, hgh, hgη, fun h => rfl, hfib⟩
  · constructor
    · rintro ⟨b, hb, hgη⟩
      exact (isFiberSystem_comp_and_fixesAndPreservesSupNorm hvol hBig hR hF hSm H hb g hg hgη).2
    · intro hgh
      exact exists_translate_of_fixesAndPreservesSupNorm H hF hgh

end Desingularization.LogResolution.FiberSystems
