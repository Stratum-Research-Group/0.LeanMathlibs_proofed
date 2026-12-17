import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CenteredDivisibleLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizationAtCenters
universe u

namespace CenterIdealNorm
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_eq_idealNorm_and_le_idealNorm_of_isCentredAt (hP : ValuativePointProperties k) (hI : IdealSheafProperties k) {W : PointSpace k K} {J : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K}
    (hV : IsNormalVariety W) (hWW : IsOpenSubspace W W) (hJ : IsCoherentIdeal W J) (hR : R ∈ W) (hc : w.IsCentredAt R) :
    (∃ g ∈ J R, idealNorm W J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm W J w := by
  obtain ⟨hJR, -, T, hTf, ⟨f0, hf0, -⟩, hT⟩ := hI.at_pt hWW hJ hR
  have hTJ : T ⊆ J R := fun x hx => by rw [hT]; exact Submodule.subset_span hx
  have hTR : T ⊆ (R : Set K) := fun x hx => hJR (hTJ hx)
  obtain ⟨⟨g, hg, e⟩, hle⟩ := hP.norm hV hR hc hTf ⟨f0, hf0⟩ hTR hT
  exact ⟨⟨g, hTJ hg, e⟩, hle⟩
end
end CenterIdealNorm

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
