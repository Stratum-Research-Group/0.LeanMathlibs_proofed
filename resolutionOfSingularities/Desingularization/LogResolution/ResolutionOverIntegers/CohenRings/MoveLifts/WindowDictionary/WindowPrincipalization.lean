import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

theorem windowPrincipalizationOfPowerDictionary (k : Type u) [CommRing k] : WindowPrincipalizationOfPowerDictionary k := by
  intro K _ _ p _ O _ _ _ Vp m t j F om V T ι kb _ _ A lies d hin J hJ
  obtain ⟨J', D, hJ'⟩ := d.fl J hJ
  choose s hs using fun i => RealPowerOfNorm.exists_isStable_principalization (A i) (hin i) (d.snc i) (J' i) (hJ' i).1
  obtain ⟨I, E, hE, hI, hIs⟩ := d.down s (fun i => (hs i).1)
  have hMI : ∀ i, IsMatchedUpToPowers (A i) (lies i) V I (s i) := fun i =>
    ⟨1, E, le_rfl, hE, fun ζ P h => by rw [pow_one, hIs i ζ P h]⟩
  have hMJ : ∀ i, IsMatchedUpToPowers (A i) (lies i) V J (J' i) := fun i =>
    ⟨D, 1, (hJ' i).2.1, le_rfl, fun ζ P h => by rw [pow_one, (hJ' i).2.2 ζ P h]⟩
  refine ⟨I, hI, fun R hR => ?_, fun P hP hCJ => ?_⟩
  · rcases d.cen I hI.1 hI.2.1 hI.2.2.1 R hR with h1 | ⟨P, hP, hπ, hc⟩
    · exact d.offZ I J hI.1 hI.2.2.1 hJ.1 hJ.2.2.1 R hR h1
    · obtain ⟨i, ζ, hl⟩ := d.exOver P hP
      obtain ⟨hζ, -, hn⟩ := d.under i ζ P hl
      have hL : ζ ∈ (A i).F.normalizedTube := ⟨hζ, hn.trans hπ⟩
      exact (d.sncIff i I J (s i) (J' i) hI hJ (hs i).1 (hJ' i).1 (hMI i) (hMJ i) ζ P hl).2
        ((hs i).2.1 ζ hL) R hR hc
  · obtain ⟨i, ζ, hl⟩ := d.exOver P hP
    obtain ⟨hζ, hP', hn⟩ := d.under i ζ P hl
    have hJb := (d.ballV i J (J' i) hJ (hJ' i).1 (hMJ i) ζ P hl).1 hCJ
    exact (d.ballV i I (s i) hI (hs i).1 (hMI i) ζ P hl).2
      ((hs i).2.2 ζ hζ (hn ▸ hP'.2) hJb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
