import Desingularization.SemistableReduction.LocalDominatingModels.RoundExtendsToCube
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RoundIdealPullback
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundExtendsToCube_of_roundTubeDescription (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube k := by
  intro A B i T N s V H a b c M e C c₀ c₁ hR σ hσ
  have hσ01 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_of_appendsBallFamily hR.app hσ
  obtain ⟨σ', hσ', hc⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_isStable_isModelCenter_iff_of_isStable Fm hR hσ01
  refine ⟨σ', hσ', fun u hu => ?_⟩
  have hcu := hc u hu
  have hgd := isGoodAtCenter_congr hcu (fun R h => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_boundaryIdeal_eq_of_isModelCenter L Fm hR h)
  refine ⟨hcu, hgd, ?_, ?_⟩
  · intro σ₂ h₂ hpe σ₂' h₂' hc₂
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.boundsMutually_of_boundsMutually L Fm Cc hR hσ01 hσ' hu hcu h₂ hpe h₂' hc₂
  · intro hg
    have hg' := hgd.1 hg
    obtain ⟨z, hz, hcz, -, ps, pa, pb, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.exists_hasCenter_isPrincipalAt_pullback L Fm Cc h4 hR hu
    have st := hR.rad.st
    exact ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.modelBoundsTaylorNorm_of_isPrincipalAt L Fm Cc h4 hR hσ' hu hcu hg' hz hcz (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hR.set.cube st.1) ps,
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.modelBoundsTaylorNorm_of_isPrincipalAt L Fm Cc h4 hR hσ' hu hcu hg' hz hcz (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hR.set.cube st.2.2.1) pa,
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.modelBoundsTaylorNorm_of_isPrincipalAt L Fm Cc h4 hR hσ' hu hcu hg' hz hcz (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hR.set.cube st.2.2.2.1) pb,
      fun hT => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.modelBoundsTaylorNorm_of_toFun_eq_one L Fm Cc h4 hR hσ hσ' hu hcu hg hT,
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.maxDerivNorm_eq_ballSup_of_eq L Fm Cc h4 hR hσ hσ' hu hcu hg⟩

end Desingularization.SemistableReduction.Cubes
