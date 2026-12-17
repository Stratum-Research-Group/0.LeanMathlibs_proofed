import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.MonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.IntegerLocalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitPart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.UnitFaceContraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A A' : Subalgebra k K} {r : ℕ}
  {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  (hA' : A' = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}))
  {P' : Ideal A'} (hP' : P'.IsPrime) (hAQ : ∀ q ∈ Q, unitMonomial e q ∈ A) (hQQ' : Q ≤ Q')

include hA' hP' hAQ hQQ' in
theorem isUnitIn_unitMonomial_contractIdeal_iff {q : Fin r → ℤ} (hq : q ∈ Q) :
    IsUnitIn (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) (unitMonomial e q) ↔ q ∈ unitFaceOfLocalization A' P' e Q' := by
  have := isUnitIn_localizationAt_contractIdeal_iff hA' hP' (a := ⟨unitMonomial e q, hAQ q hq⟩)
  simp only at this
  rw [this]
  exact ⟨fun h => ⟨hQQ' hq, h⟩, fun h => h.2⟩

include hA' hP' hAQ hQQ' in
theorem isUnitIn_unitMonomial_of_mem_span_unitFace {w : Fin r → ℤ} (hw : w ∈ Submodule.span ℤ {q | q ∈ Q ∧ q ∈ unitFaceOfLocalization A' P' e Q'}) :
    IsUnitIn (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) (unitMonomial e w) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_sub_of_mem_span ((faceOf_unitExponents hA').inter_of_le hQQ') hw
  have hua := (isUnitIn_unitMonomial_contractIdeal_iff hA' hP' hAQ hQQ' ha.1).2 ha.2
  have hub := (isUnitIn_unitMonomial_contractIdeal_iff hA' hP' hAQ hQQ' hb.1).2 hb.2
  rw [unitMonomial_sub, div_eq_mul_inv]
  have hub' : IsUnitIn (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) (unitMonomial e b)⁻¹ :=
    ⟨hub.2.2, inv_ne_zero hub.2.1, by rw [inv_inv]; exact hub.1⟩
  exact (isUnitIn_mul_iff hua.1 hub'.1).2 ⟨hua, hub'⟩

include hA' hP' hAQ hQQ' in
theorem nonunitMonomialIdeal_contractIdeal_subset : nonunitMonomialIdeal (localizationAt A (contractIdeal (le_of_eq_adjoin_union_unitMonomial hA') P')) e Q ⊆ nonunitMonomialIdeal (localizationAt A' P') e Q' := by
  intro x hx
  apply spanIn_mono _ (spanIn_subset_of_le (localizationAt_contractIdeal_le_localizationAt hA' hP') hx)
  rintro f ⟨q, hq, rfl, hn⟩
  refine ⟨q, hQQ' hq, rfl, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A' P' (unitMonomial_mem_of_eq_adjoin hA' (hQQ' hq)), fun hu => hn.2 ?_⟩
  exact (isUnitIn_unitMonomial_contractIdeal_iff hA' hP' hAQ hQQ' hq).2 ⟨hQQ' hq, hu⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.UnitFaceContraction
