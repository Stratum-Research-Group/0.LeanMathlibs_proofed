import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.TubeLogRegularity
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundIdealPullback
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem roundOnCube_of_roundTubeProperties (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k) : RoundOnCube k := by
  intro A B i T N s V H a b c M e C c₀ c₁ hR σ hσ
  obtain ⟨σ', hσ', hc⟩ := exists_isStable_isCenterOnModel_iff Fm hR (isStableIdeal_of_appendsBallFamily hR.app hσ)
  refine ⟨σ', hσ', fun u hu => ⟨hc u hu, isLogRegularAtCenter_congr (hc u hu) (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h), ?_, ?_⟩⟩
  · intro σ₂ h₂ hpe σ₂' h₂' hc₂
    exact isEquivalentAt_of_seeEachOther L Fm Cc hR (isStableIdeal_of_appendsBallFamily hR.app hσ) hσ' hu (hc u hu) h₂ hpe h₂' hc₂
  · intro hg
    have hg' := (isLogRegularAtCenter_congr (hc u hu) (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h)).1 hg
    obtain ⟨z, hz, hcz, -, ps, pa, pb, -⟩ := exists_center_isPrincipalAt_pullback L Fm Cc h4 hR hu
    have st := hR.rad.st
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact isDominatedAt_of_isPrincipalAt L Fm Cc h4 hR hσ' hu (hc u hu) hg' hz hcz
        (isStable_pullbackIdeal Fm hR.set.cube st.1) ps
    · exact isDominatedAt_of_isPrincipalAt L Fm Cc h4 hR hσ' hu (hc u hu) hg' hz hcz
        (isStable_pullbackIdeal Fm hR.set.cube st.2.2.1) pa
    · exact isDominatedAt_of_isPrincipalAt L Fm Cc h4 hR hσ' hu (hc u hu) hg' hz hcz
        (isStable_pullbackIdeal Fm hR.set.cube st.2.2.2.1) pb
    · exact fun hT => isDominatedAt_pullbackIdeal_of_toFun_eq_one L Fm Cc h4 hR hσ hσ' hu (hc u hu) hg hT
    · exact maxDerivNorm_pred_eq_ballSup_one L Fm Cc h4 hR hσ hσ' hu (hc u hu) hg

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
