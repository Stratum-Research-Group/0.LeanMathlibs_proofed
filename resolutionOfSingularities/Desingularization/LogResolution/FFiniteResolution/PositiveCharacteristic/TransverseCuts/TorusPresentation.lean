import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.UnitPowerSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TorusPresentationPBasis
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
universe u

theorem of_isTorusPresentation_of_isLocalSubalgebra {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hT : TorusPresentationProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    (G : TorusGrading k K j) (tor : LocalPresentation k K) (S R : Subalgebra k K),
    IsTorusPresentation G tor → G.IsGradedSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsCarriedBy R S tor.τ := by
  intro K _ _ j G tor S R h hS hSR _
  have hloc : IsLocalizationOf S S := ⟨le_rfl, fun x hx => ⟨x, hx, 1, S.one_mem, isUnitIn_one S, (div_one x).symm⟩⟩
  have hkeep : Preserves tor.τ S := hT.keeps h hS hloc
  have hp : 1 < ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]; exact Desingularization.LogResolution.FFiniteCharPos.pos
  refine ⟨hSR, hkeep, ⟨0, S.zero_mem, ⟨R.zero_mem, fun hu => hu.2.1 rfl⟩, fun f hf n => ?_, fun c => ?_⟩,
    movesPBasisRationally_of_isTorusPresentation hp h⟩
  · cases n with
    | zero =>
      refine ⟨1, 0, tor.τ f, fun d => ?_, fun d => ?_, MvPolynomial.coeff_zero_one, hkeep f hf, ?_⟩
      · rw [MvPolynomial.coeff_one]; split_ifs
        · exact S.one_mem
        · exact S.zero_mem
      · rw [MvPolynomial.coeff_zero_apply]; exact S.zero_mem
      · simp only [pow_zero, map_one, MvPolynomial.coe_one, MvPolynomial.coe_zero, one_mul, sub_zero]
    | succ n =>
      obtain ⟨M, hM⟩ := exists_unitSeries_mul_mem h hS hf
      obtain ⟨Q, hQ, hQe⟩ := exists_mvPolynomial_of_mem_polynomialSubalgebra (hM 0)
      obtain ⟨U, hU, hUe⟩ := exists_mvPolynomial_of_mem_polynomialSubalgebra (unitSeries_mem S tor.N (M + 0))
      refine ⟨U, Q, 0, hU, hQ, ?_, fun d => by rw [map_zero]; exact S.zero_mem, ?_⟩
      · rw [← MvPolynomial.coeff_coe, hUe, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_unitSeries]
      · rw [hUe, hQe, sub_self, mul_zero]
  · refine ⟨0, fun d => by rw [map_zero]; exact S.zero_mem, ?_⟩
    rw [mul_zero, sub_eq_zero]
    have hc : algebraMap k K c ∈ G.pc 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one
    have e := h.2.2.choose_spec 0 _ hc
    simpa using e

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
