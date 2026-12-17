import Foliation.Curves.GaloisCharts.CoarseSpaceDominationTransfer
import Foliation.Curves.GaloisCharts.ResolutionContainsBaseSeparatedRegular

open Foliation.Statement.CompleteModels Foliation.Curves.GaloisCharts

universe u

namespace Foliation.Curves.GaloisCharts

theorem descendedResolutionDominatesModel_of_containBase_regular (h0 : ResolutionLocalRingsContainBase.{u}) (h3 : ResolutionLocalRingsRegular.{u}) : DescendedResolutionDominatesModel.{u} := by
  intro R hR k K L _ _ _ _ _ _ _ _ _ sW AW A hAfg hAfr hAic hAW hDt O hO
  obtain ⟨hF, hI⟩ := integralClosureIn_hasFractionField_integrallyClosed (L := L) A hAfg hAfr hAic
  have hDO := h0 R hR k L (integralClosureIn k A L) hDt hF hI O hO
  have : IsLocalRing O := (h3 R hR k L (integralClosureIn k A L) hDt hF hI O hO).toIsLocalRing
  have hAO : ∀ a : A, algebraMap K L (a : K) ∈ O := fun a => hDO (algebraMap_mem_integralClosureIn A a)
  let φ : A →+* O := ((algebraMap K L).comp A.val.toRingHom).codRestrict O hAO
  let P : Ideal A := (IsLocalRing.maximalIdeal O).comap φ
  have hP : P.IsPrime := Ideal.comap_isPrime φ (IsLocalRing.maximalIdeal O)
  have hc : ∀ a : A, a ∈ P ↔ IsNonunitIn (comapBaseField k K O : Set K) (a : K) := by
    intro a
    show φ a ∈ IsLocalRing.maximalIdeal O ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, subalgebra_isUnit_iff, isNonunitIn_comapBaseField_iff']
    show ¬ (algebraMap K L (a : K) ≠ 0 ∧ (algebraMap K L (a : K))⁻¹ ∈ O) ↔ _
    simp only [IsNonunitIn, SetLike.mem_coe, ne_eq, not_and]
    tauto
  refine ⟨localizationSubalgebra' A P hP, hAW _ ⟨P, hP, rfl⟩, ?_⟩
  rw [coe_localizationSubalgebra']
  exact ringDominates_localizationSet_of_nonunits_eq A P (comapBaseField k K O) (fun a => mem_comapBaseField'.2 (hAO a)) hc

theorem descendedResolutionDominatesModel : DescendedResolutionDominatesModel.{u} := descendedResolutionDominatesModel_of_containBase_regular resolutionLocalRingsContainBase resolutionLocalRingsRegular

end Foliation.Curves.GaloisCharts
