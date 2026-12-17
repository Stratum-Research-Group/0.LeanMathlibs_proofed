import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace PullbackUnderDomination
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem subset_radicalIn_of_mem_boundaryMonoid {π J : IdealSheaf Λ K} {R : Subalgebra Λ K} {g : K} (hg : g ∈ J R) (hm : g ∈ boundaryMonoid π R) :
    π R ⊆ radicalIn R (J R) := by
  intro f hf
  obtain ⟨hfR, n, hn⟩ := hm.2.2 hf
  exact ⟨hfR, n, CoherentIdeal.spanIn_mono (Set.singleton_subset_iff.2 hg) hn⟩

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace Λ K} {J : IdealSheaf Λ K} {S : Subalgebra Λ K} (h : S ∈ normalizedBlowup W J) :
    ∃ R ∈ W, Dominates S R := by
  obtain ⟨R, hR, _, _, _, _, _, _, hd⟩ := h
  exact ⟨R, hR, hd⟩

theorem pullback_eq_spanIn_of_dominates (hV : VarietyProperties Λ) {W V : PointSpace Λ K} (hW : IsNormalVariety W) (hVW : V ⊆ W) {J : IdealSheaf Λ K}
    {S R : Subalgebra Λ K} (hS : IsLocalSubalgebra S) (hR : R ∈ V) (hd : Dominates S R) : pullback V J S = spanIn S (J R) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R1, h1, hd1, hf⟩
    rwa [hV.dom_eq hW (hVW h1) (hVW hR) hS hd1 hd] at hf
  · intro hf
    exact ⟨R, hR, hd, hf⟩

theorem isLocalSubalgebra_of_mem (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) {W : PointSpace Λ K} (hW : IsNormalVariety W) {S : Subalgebra Λ K}
    (hS : S ∈ W) : IsLocalSubalgebra S := by
  obtain ⟨A, -, hA, -⟩ := hV.pt hW hS
  exact CoherentIdeal.isLocalSubalgebra_of_mem_spec hB hA

end PullbackUnderDomination

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
