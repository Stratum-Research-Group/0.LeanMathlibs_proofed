import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.WittVectorRepresentatives
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalizedUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
universe u

namespace BaseRestriction
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

lemma isCentredAt_of_dominates {w : LocalSeminorm Λ K} {R R₀ : Subalgebra Λ K} (hc : w.IsCentredAt R) (hd : Dominates R R₀) :
    w.IsCentredAt R₀ := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  have h := (hc.2 f (hd.1 hf)).2
  constructor
  · intro hlt hU
    exact h.1 hlt ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro hn
    exact h.2 (hd.2 ⟨hf, hn⟩).2

lemma localSeminorm_le_of_mem_spanIn {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hc : w.IsCentredAt R) {S : Set K} (hS : S ⊆ R) {c : ℝ}
    (hc0 : 0 ≤ c) (h : ∀ s ∈ S, w.v s ≤ c) {f : K} (hf : f ∈ spanIn R S) : w.v f ≤ c := by
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero =>
      have h0 : w.v 0 = 0 := (w.supp 0 (hc.1 R.zero_mem)).2 (fun hU => hU.2.1 rfl)
      rw [h0]
      exact hc0
  | add y z hy' hz' hy hz =>
      exact le_trans (w.add _ (hc.1 (SeparatedCenters.mem_of_mem_spanIn hS hy')) _ (hc.1 (SeparatedCenters.mem_of_mem_spanIn hS hz')))
        (max_le hy hz)
  | smul r y hy' hy =>
      rw [Subalgebra.smul_def, smul_eq_mul, w.mul _ (hc.1 r.2) _ (hc.1 (SeparatedCenters.mem_of_mem_spanIn hS hy'))]
      exact le_trans (mul_le_of_le_one_left (w.nonneg y) (hc.2 r r.2).1) hy

end BaseRestriction

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
