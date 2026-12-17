import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.MaximumOnUnitDisc
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealTowers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace UntiltIdealNormOnTower
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isCentredAt_of_dominates {w : LocalSeminorm Λ K} {R R₀ : Subalgebra Λ K} (hc : w.IsCentredAt R) (hd : Dominates R R₀) :
    w.IsCentredAt R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  constructor
  · intro hlt hU
    exact ((hc.2 f (hd.1 hf)).2.1 hlt) ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro hnU
    exact (hc.2 f (hd.1 hf)).2.2 (hd.2 ⟨hf, hnU⟩).2

theorem spanIn_eq_spanIn_one_of_one_mem {R : Subalgebra Λ K} {S : Set K} (hS : S ⊆ R) (h1 : (1 : K) ∈ spanIn R S) :
    spanIn R S = spanIn R {1} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · apply Submodule.span_le.2
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨x, hS hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 h1)

end
end UntiltIdealNormOnTower

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
