import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrValuationOfNotIntegralOverIdeal

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution

namespace IntegralOverIdealValuation

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

theorem zero_isIntegralOverIdeal (I : Ideal R) : IsIntegralOverIdeal I 0 :=
  ⟨1, fun _ => 0, fun _ _ => Ideal.zero_mem _, by simp⟩

end IntegralOverIdealValuation

open Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation

theorem closedPointDvrCriterionIntegralOverIdeal : ClosedPointDvrCriterionIntegralOverIdeal.{u} := by
  intro R _ _ _ _ hR I h hval
  by_contra hni
  have hh : h ≠ 0 := by
    rintro rfl
    exact hni (zero_isIntegralOverIdeal I)
  have hm : IsLocalRing.maximalIdeal R ≠ ⊥ := fun e =>
    hR (IsLocalRing.isField_iff_maximalIdeal_eq.mpr e)
  obtain ⟨V, hdvr, hRV, hm1, hlt⟩ := exists_dvr_valuation_lt_of_not_isIntegralOverIdeal I h hh hni (IsLocalRing.maximalIdeal R)
    (fun b hb => IsLocalRing.isUnit_one_sub_self_of_mem_nonunits b hb) (Or.inr hm)
  obtain ⟨a, ha, hle⟩ := hval V hdvr hRV hm1
  exact absurd (hlt a ha) (not_lt.mpr hle)

end Desingularization.LogResolution.ExistenceOfResolution
