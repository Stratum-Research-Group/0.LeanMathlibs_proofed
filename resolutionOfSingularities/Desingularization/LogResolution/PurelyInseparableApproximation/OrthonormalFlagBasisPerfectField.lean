import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PurelyInseparableApproximation.LinearIndependentSpanningExtension
universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

theorem existsOrthonormalFlagBasis_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsOrthonormalFlagBasis k p := by
  intro K P _ _ _ _ _ η n n' j T _hbig r h₀ S hli
  have hind0 : LinearIndependentOver T.K' (fun i => η (h₀ i)) := by
    intro g hg h0 i
    have hzero := Fintype.linearIndependent_iff.1 hli (fun i => ⟨g i, hg i⟩) (by
      rw [← h0]; rfl) i
    simpa using congrArg Subtype.val hzero
  obtain ⟨M, hr, h, hh, hind, hspan⟩ := exists_extend_linearIndependentOver_spanning T.K' η h₀ hind0 S
  obtain ⟨A, hAm, hAd, hAt, hAle, hAo⟩ := hasOrthonormalFlag_of_linearIndependentOver T.sph T.le₁ T.P₀_onto (fun i => η (h i)) hind
  refine ⟨M, hr, h, A, ⟨hAm, hAd, hAt, hAle, hAo⟩, hh, fun g hg => ?_⟩
  obtain ⟨c, hc, hce⟩ := hspan g hg
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun i => ⟨c i, hc i⟩, by rw [hce]; rfl⟩

end Desingularization.LogResolution.DeckTransformations
