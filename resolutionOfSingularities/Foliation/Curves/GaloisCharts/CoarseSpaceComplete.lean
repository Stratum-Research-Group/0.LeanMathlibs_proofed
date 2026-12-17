import Foliation.Curves.GaloisCharts.CoarseSpaceDominationTransfer
import Foliation.Curves.GaloisCharts.ResolutionCompleteness

open Foliation.Statement.CompleteModels Foliation.Curves.GaloisCharts

universe u

namespace Foliation.Curves.GaloisCharts

theorem descendedResolutionComplete_of_resolutionComplete (h2 : ResolutionLocalRingsComplete.{u}) : DescendedResolutionComplete.{u} := by
  intro R hR k K L _ _ _ _ _ _ _ _ _ A hAfg hAfr hAic hDt V hV hAV
  obtain ⟨hF, hI⟩ := integralClosureIn_hasFractionField_integrallyClosed (L := L) A hAfg hAfr hAic
  obtain ⟨W, hW⟩ := exists_valuationSubring_comap_algebraMap_eq (L := L) V
  have hWk : IsValuationRingOver k W := by
    intro c
    rw [IsScalarTower.algebraMap_apply k K L, hW]
    exact hV c
  have hDW : ((integralClosureIn k A L : Subalgebra k L) : Set L) ⊆ W := by
    intro x hx
    exact mem_valuationSubring_of_isIntegral (R := A) W (fun r => (hW (r : K)).2 (hAV r.2)) x hx
  obtain ⟨O, hO, hdom⟩ := h2 R hR k L (integralClosureIn k A L) hDt hF hI W hWk hDW
  refine ⟨O, hO, fun x hx => ?_, fun z hz => ?_⟩
  · exact (hW x).1 (hdom.1 (mem_comapBaseField'.1 hx))
  · rw [isNonunitIn_comapBaseField_iff', hdom.2 _ (mem_comapBaseField'.1 hz)]
    exact (isNonunitIn_iff_of_map (algebraMap K L) (W : Set L) (V : Set K) hW z).symm

theorem descendedResolutionComplete : DescendedResolutionComplete.{u} := descendedResolutionComplete_of_resolutionComplete resolutionLocalRingsComplete

end Foliation.Curves.GaloisCharts
