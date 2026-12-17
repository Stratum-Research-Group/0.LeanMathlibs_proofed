import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ModelControlsIdeal
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomializationCalculus

universe u

theorem monomializationCalculus_of_localResolutionHypotheses {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (H : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LocalResolutionHypotheses k) : MonomializationCalculus k := by
  intro A w hw I I' J hI hI' hJ
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenter H hw.1
  refine ⟨fun s₁ s₂ => Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomializationCalculus.modelControlsIdealAt_trans H C hI hI' hJ s₁ s₂, fun s => modelControlsIdealAt_oneIdeal H C hI s, fun s => ?_,
    fun R h g p => modelControlsIdealAt_of_isLogRegular H C hI hJ ⟨h.1, h.2⟩ g ?_, fun R h h' g => ⟨modelControlsIdealAt_of_isLogRegular H C hI hI' ⟨h.1, h.2⟩ g
      (C.isPrincipalSubmodule_of_isCenterInBlowup H hI'.1 ⟨h'.1, h'.2⟩), modelControlsIdealAt_of_isLogRegular H C hI' hI ⟨h'.1, h'.2⟩ g (C.isPrincipalSubmodule_of_isCenterInBlowup H hI.1 ⟨h.1, h.2⟩)⟩,
    fun R h s => exists_mono_eq_valuation_of_modelControlsIdealAt H C hI hJ ⟨h.1, h.2⟩ s, ?_, normalizedBlowup_one_eq A.F H.nv⟩
  · obtain ⟨R, hR, c, C', -⟩ := s
    exact ⟨R, ⟨hR, c⟩, ⟨C'⟩⟩
  · obtain ⟨g, hg⟩ := p
    rw [C.pullback_eq_span h.2 (C.le_of_isCenterInBlowup ⟨h.1, h.2⟩)] at hg
    exact ⟨g, SetLike.coe_injective hg⟩
  · have so := H.so _ _ A.F A.c
    have key := (so.2 _ _ so.1 so.1).2.2 0
    rwa [powIdeal_zero] at key

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
