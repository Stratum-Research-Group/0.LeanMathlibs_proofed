import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TensorStableExtension
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation

theorem existsWeightFrame {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsWeightFrame k p := by
  intro K P _ _ _ _ _ η n n' j T _hbig r h₀ S hli
  have hind0 : InductiveHypothesis T.K' (fun i => η (h₀ i)) := by
    intro g hg h0 i
    have key := Fintype.linearIndependent_iff.1 hli (fun i => ⟨g i, hg i⟩) (by
      rw [← h0]; rfl) i
    simpa using congrArg Subtype.val key
  obtain ⟨M, hr, h, hh, hind, hspan⟩ := exists_extension T.K' η h₀ hind0 S
  obtain ⟨A, hAm, hAd, hAt, hAle, hAo⟩ := approximationSequence_spec T.sph T.le₁ T.P₀_onto (fun i => η (h i)) hind
  refine ⟨M, hr, h, A, ⟨hAm, hAd, hAt, hAle, hAo⟩, hh, fun g hg => ?_⟩
  obtain ⟨c, hc, hce⟩ := hspan g hg
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun i => ⟨c i, hc i⟩, by rw [hce]; rfl⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
