import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientPrincipalPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem modelsDescendToTorusQuotient_of_torsorBlowup (k : Type u) [CommRing k] (hNV : NormalizedBlowupIsVariety k) (hQ : WeightZeroIdealIsAdmissible k) (hN : WeightZeroIdealNormEqPow k)
    (hIn : TorsorBlowupComapMem k) (hOn : TorsorBlowupComapSurjective k) (hOp : QuotientOpenOfHomogeneousOpen k) (hPre : MemOfComapEqOfHomogeneousOpen k) : ModelsDescendToTorusQuotient k := by
  intro K K' _ _ _ _ _ _ _ _ j F W V' Nn Dd r T F' Jp hW hV' hne hinv hr htors hT hJ
  have H : TorsorDescentHypotheses F W V' Nn Dd r T F' Jp := ⟨hW, hV', hne, hinv, hr, htors, hT, hJ⟩
  refine ⟨(hNV K' (j + 1) F' F'.X Jp F'.var F'.inv hJ.1 hJ.2.1).2.1,
    ⟨weightZeroPowIdeal F'.X Jp r, hQ K K' j F W V' Nn Dd r T F' Jp H,
    ?_, hN K K' j F W V' Nn Dd r T F' Jp H⟩, ?_, ?_⟩
  · ext R
    constructor
    · rintro ⟨R', h, rfl⟩
      exact hIn K K' j F W V' Nn Dd r T F' Jp H R' h
    · intro h
      obtain ⟨R', h', e⟩ := hOn K K' j F W V' Nn Dd r T F' Jp H R h
      exact ⟨R', h', e⟩
  · intro O' hO hOi
    refine ⟨hOp K K' j F W V' Nn Dd r T F' Jp H O' hO hOi, ?_⟩
    ext R'
    constructor
    · intro h
      exact ⟨hO.1 h, R', h, rfl⟩
    · rintro ⟨h1, R0, h0, e⟩
      exact hPre K K' j F W V' Nn Dd r T F' Jp H O' hO hOi R' h1 R0 h0 e.symm
  · intro O' I hO _ _ h
    exact TorusQuotientPrincipal.isPrincipalAt_pullback_of_mem_torusQuotient hO.1 I h

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
