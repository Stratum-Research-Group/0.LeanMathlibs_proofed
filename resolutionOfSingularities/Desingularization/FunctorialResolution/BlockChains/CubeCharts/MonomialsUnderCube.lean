import Desingularization.SemistableReduction.CubeCharts.MonomialsUnderCube
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.PullbackAlongCube
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.IdealRadicals
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.monomialsMapUnderCube_of_separated (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.MonomialsMapUnderCube k := by
  intro A B i ι _ v N hc y' hy' hR'
  obtain ⟨R'₀, hR'₀, hy'R⟩ := hR'
  have hva : ∀ a, ∀ R' ∈ B.space, v a ∈ Desingularization.LogRegularModels.monomials B.F.π R' :=
    fun a => ((hF.cubeProperties A B i ι v N hc).2.2.2.2.2.1 a).2
  refine ⟨fun a => ?_, fun y hy hR hdom => ?_⟩
  · have h0 := hva a R'₀ hR'₀
    refine ⟨hy'R.1 h0.1, h0.2.1, ?_⟩
    apply spanIn_subset_radical y' y' le_rfl (hy'R.1 h0.1)
    rintro f ⟨R', hR', hd, hf⟩
    exact radical_subset_of_le hd.1 ((hva a R' hR').2.2 hf)
  · obtain ⟨R₀, hR₀, hyR⟩ := hR
    have hkey := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IdealRadicals.pullback_pullbackAlong_eq_spanIn_image k hV hI hc A.F.π hR₀ hy hyR hy' hR'₀ hy'R hdom
    have hBπ : B.uniformizerIdeal y' = Desingularization.LogRegularModels.spanIn y' (i '' A.uniformizerIdeal y) := by
      rw [← hkey]
      exact pullback_congr (fun R hR => hc.π_eq R hR) y'
    refine ⟨fun m hm => ⟨hdom.1 ⟨m, hm.1, rfl⟩, (map_ne_zero i).2 hm.2.1, ?_⟩, fun p hp => ?_⟩
    · rw [hBπ]
      apply spanIn_subset_radical y' y' le_rfl (hdom.1 ⟨m, hm.1, rfl⟩)
      rintro _ ⟨g, hg, rfl⟩
      exact map_mem_radical_map i y y' hdom.1 (hm.2.2 hg)
    · rw [hBπ, hp, spanIn_image_spanIn i hdom.1, Set.image_singleton]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.isPrincipalAtPullbackCube_of_chartSpectrum (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsGoodModelOnProductCube.IsPrincipalAtPullbackCube k := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU hsq J _ z y' hz hzR hy'pt hy'R hdomz hpr
  obtain ⟨R, hR, hzR⟩ := hzR
  obtain ⟨R', hR', hy'R'⟩ := hy'R
  obtain ⟨g, hg⟩ := hpr
  have hy' : IsLocalSubalgebra y' := (hB.pt hy'pt).1
  have hy : IsLocalSubalgebra (z.comap iU) := isLocalRing_comap iU z hz
  have hmem : R ∈ cubeExtensionSpace iU A₀.F.X A₀.F.π u N := hsq.cU.X_eq ▸ hR
  obtain ⟨R₀, hR₀, hd, -⟩ := hmem
  have hyR₀ : Desingularization.LogRegularModels.Dominates (z.comap iU) R₀ := dominates_comap_of_dominates_map iU R₀ z (dominates_trans hzR hd)
  have hzy : Desingularization.LogRegularModels.Dominates z ((z.comap iU).map iU) := dominates_map_comap iU z
  have k1 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IdealRadicals.pullback_pullbackAlong_eq_spanIn_image k hV hI hsq.cU J hR₀ hy hyR₀ hz hR hzR hzy
  have hcomp : jc.comp ic = jU.comp iU := AlgHom.ext fun f => (hsq.comm f).symm
  have hdom' : Desingularization.LogRegularModels.Dominates y' ((z.comap iU).map (jc.comp ic)) := by
    rw [hcomp, ← Subalgebra.map_map]
    exact dominates_trans hdomz (dominates_map jU hzy)
  have k2 := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IdealRadicals.pullback_pullbackAlong_eq_spanIn_image k hV hI hsq.B0 J hR₀ hy hyR₀ hy' hR' hy'R' hdom'
  refine ⟨jU g, ?_⟩
  rw [k2, hcomp, AlgHom.coe_comp, Set.image_comp, ← spanIn_image_spanIn jU hdomz.1, ← k1, hg,
    spanIn_image_spanIn jU hdomz.1, Set.image_singleton]

end Desingularization.SemistableReduction.CubeTranslations.ExistsGoodModelOnProductCube
