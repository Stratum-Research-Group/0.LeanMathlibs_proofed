import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.TubeBallSup
import Desingularization.SemistableReduction.LocalDominatingModels.RoundIdealPullback
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes.RoundExtendsToCube
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem roundExtendsToCube_of_roundTubeDescription (L : LocalAlgebraInputs k) (Fm : CubeTorusBallProperties k) (Cc : NormCalculus k) (h4 : RoundTubeDescription k) : RoundExtendsToCube k := by
  intro A B i T N s V H a b c M e C c₀ c₁ hR σ hσ
  have hσ01 := isStable_of_appendsBallFamily hR.app hσ
  obtain ⟨σ', hσ', hc⟩ := exists_isStable_isModelCenter_iff_of_isStable Fm hR hσ01
  refine ⟨σ', hσ', fun u hu => ?_⟩
  have hcu := hc u hu
  have hgd := isGoodAtCenter_congr hcu (fun R h => pullback_boundaryIdeal_eq_of_isModelCenter L Fm hR h)
  refine ⟨hcu, hgd, ?_, ?_⟩
  · intro σ₂ h₂ hpe σ₂' h₂' hc₂
    exact boundsMutually_of_boundsMutually L Fm Cc hR hσ01 hσ' hu hcu h₂ hpe h₂' hc₂
  · intro hg
    have hg' := hgd.1 hg
    obtain ⟨z, hz, hcz, -, ps, pa, pb, -⟩ := exists_hasCenter_isPrincipalAt_pullback L Fm Cc h4 hR hu
    have st := hR.rad.st
    exact ⟨modelBoundsTaylorNorm_of_isPrincipalAt L Fm Cc h4 hR hσ' hu hcu hg' hz hcz (isStable_pullAlong Fm hR.set.cube st.1) ps,
      modelBoundsTaylorNorm_of_isPrincipalAt L Fm Cc h4 hR hσ' hu hcu hg' hz hcz (isStable_pullAlong Fm hR.set.cube st.2.2.1) pa,
      modelBoundsTaylorNorm_of_isPrincipalAt L Fm Cc h4 hR hσ' hu hcu hg' hz hcz (isStable_pullAlong Fm hR.set.cube st.2.2.2.1) pb,
      fun hT => modelBoundsTaylorNorm_of_toFun_eq_one L Fm Cc h4 hR hσ hσ' hu hcu hg hT,
      maxDerivNorm_eq_ballSup_of_eq L Fm Cc h4 hR hσ hσ' hu hcu hg⟩

end Desingularization.SemistableReduction.Cubes
