import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.StableIdealOverOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace StableIdealOverOpen
namespace CenterUnderDomination
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

lemma isCentredAt_of_dominates {w : LocalSeminorm Λ K} {R R₀ : Subalgebra Λ K} (hc : w.IsCentredAt R) (hd : Dominates R R₀) :
    w.IsCentredAt R₀ := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  have h := (hc.2 f (hd.1 hf)).2
  rw [h]
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn hu
    exact (hd.2 ⟨hf, hn⟩).2 hu

end CenterUnderDomination
end StableIdealOverOpen
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
