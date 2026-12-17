import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation
universe u

theorem quotientIsDomainWithMonomialValuations_of_properties (k : Type u) [CommRing k] (hA : QuotientMonomialIdealProperties k) : QuotientIsDomainWithMonomialValuations k := by
  intro r Q p S _ _ z _ FF hyp
  refine ⟨isDomain_localizationQuotient hA hyp, fun f _ => exists_isAntichainModFace_monomial_expansion hyp f, ?_,
    fun m m' q0 hmm => exists_unit_mul_monomial_of_mul_eq_monomial hA hyp m m' q0 hmm⟩
  intro lam hlam0 hlamF _
  exact ⟨monomialValuation hyp lam,
    fun f g => ⟨monomialValuation_mul hA hyp lam hlam0 hlamF f g, min_le_monomialValuation_add hA hyp lam hlam0 hlamF f g⟩,
    monomialValuation_eq_top_iff hyp lam,
    fun s h hsQ hsa hh => monomialValuation_sum_eq_inf hA hyp lam hlam0 hlamF hsQ hsa hh⟩

theorem quotientIsDomainWithMonomialValuations (k : Type u) [CommRing k] : QuotientIsDomainWithMonomialValuations k :=
  quotientIsDomainWithMonomialValuations_of_properties k (quotientMonomialIdealProperties k)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
