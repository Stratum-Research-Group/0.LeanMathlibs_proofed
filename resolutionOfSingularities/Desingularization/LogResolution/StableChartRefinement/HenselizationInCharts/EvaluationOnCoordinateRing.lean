import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TightRadius
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CoefficientBoundsOnCenterLocalization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable def truncPolynomialAt (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (f : L) (E : ℕ) : MvPolynomial (Fin N) L :=
  ∑ i ∈ Finset.range E, MvPolynomial.monomial (Finsupp.single j i) (PowerSeries.coeff i (A.τ f) * z' ^ i)

theorem truncPolynomialAt_coeff (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (f : L) {E e : ℕ} (he : e < E) :
    (truncPolynomialAt A z' j f E).coeff (Finsupp.single j e) = PowerSeries.coeff e (A.τ f) * z' ^ e := by
  classical
  unfold truncPolynomialAt
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Finsupp.single_injective j h)
  · intro h
    exact absurd (Finset.mem_range.mpr he) h

theorem eval₂_truncPolynomialAt (A : PowerSeriesFlow L) {N : ℕ} (z' : L) (j : Fin N) (f : L) (E : ℕ) (a : Fin N → Ω) :
    MvPolynomial.eval₂ (L.val : L →+* Ω) a (truncPolynomialAt A z' j f E) =
      ∑ i ∈ Finset.range E, A.coeff i f * ((z' : Ω) * a j) ^ i := by
  unfold truncPolynomialAt
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_single_index (by simp)]
  simp [PowerSeriesFlow.coeff, expansionCoeff, mul_pow]
  ring

variable [CompleteSpace Ω]

theorem coeff_mul_pow_le_nnnorm_evalSeries (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
    {t M r : ℝ≥0} (hr : r < 1) (hb : ‖(z' : Ω) * a j‖₊ ≤ t * r) {f : L} (hf : CoeffBounded A t M f) (e : ℕ) :
    ‖A.coeff e f‖₊ * ‖(z' : Ω)‖₊ ^ e ≤ ‖evalSeries A ((z' : Ω) * a j) f‖₊ := by
  have hs := hasSum_evalSeries A hf hb hr
  have ht := (continuous_nnnorm.tendsto _).comp hs.tendsto_sum_nat
  refine ge_of_tendsto ht ?_
  filter_upwards [Filter.eventually_gt_atTop e] with E hE
  have h := hG.2 (truncPolynomialAt A z' j f E) (Finsupp.single j e)
  rw [truncPolynomialAt_coeff A z' j f hE, eval₂_truncPolynomialAt] at h
  simpa [normValuation_apply, PowerSeriesFlow.coeff, expansionCoeff, mul_pow] using h

end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace BoundedCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} [CompleteSpace Ω]

section
variable (A : PowerSeriesFlow L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussPoint (normValuation Ω) L.val a 1) (z' : L) (j : Fin N)
  (hz : ‖(z' : Ω)‖₊ ≤ A.radius)

include hG in
theorem nnnorm_mul_coord_eq : ‖(z' : Ω) * a j‖₊ = ‖(z' : Ω)‖₊ := by
  have : ‖a j‖₊ = 1 := hG.1 j
  rw [nnnorm_mul, this, mul_one]

include hz in
theorem nnnorm_param_lt_one : ‖(z' : Ω)‖₊ < 1 := hz.trans_lt ((radius_le_radiusCap A).trans_lt A.cap_lt)

include hG hz in
theorem nnnorm_mul_coord_le_one_mul : ‖(z' : Ω) * a j‖₊ ≤ 1 * ‖(z' : Ω)‖₊ := by rw [nnnorm_mul_coord_eq hG, one_mul]

include hG hz in
theorem evalSeries_mul_of_mem_axisRing {f g : L} (hf : (f : Ω) ∈ A.Sg) (hg : (g : Ω) ∈ A.Sg) :
    evalSeries A ((z' : Ω) * a j) (f * g) = evalSeries A ((z' : Ω) * a j) f * evalSeries A ((z' : Ω) * a j) g :=
  evalSeries_mul A (coeffBounded_of_mem_axisRing A hf) (coeffBounded_of_mem_axisRing A hg) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (nnnorm_param_lt_one A z' hz)

include hG hz in
theorem evalSeries_add_of_mem_axisRing {f g : L} (hf : (f : Ω) ∈ A.Sg) (hg : (g : Ω) ∈ A.Sg) :
    evalSeries A ((z' : Ω) * a j) (f + g) = evalSeries A ((z' : Ω) * a j) f + evalSeries A ((z' : Ω) * a j) g :=
  evalSeries_add A (coeffBounded_of_mem_axisRing A hf) (coeffBounded_of_mem_axisRing A hg) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (nnnorm_param_lt_one A z' hz)

include hG hz in
theorem nnnorm_evalSeries_of_mem_axisRing {f : L} (hf : (f : Ω) ∈ A.Sg) : ‖evalSeries A ((z' : Ω) * a j) f‖₊ = ‖(f : Ω)‖₊ := by
  refine le_antisymm ?_ ?_
  · refine nnnorm_le_of_hasSum_of_le (hasSum_evalSeries A (coeffBounded_of_mem_axisRing A hf) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (nnnorm_param_lt_one A z' hz)) _ fun e => ?_
    rw [nnnorm_mul, nnnorm_pow, nnnorm_mul_coord_eq hG]
    exact isNormNonincreasingOnDisc_mono A (isNormNonincreasingOnDisc_radius A) hz f e
  · simpa [coeff_zero_apply] using coeff_mul_pow_le_nnnorm_evalSeries A hG z' j (nnnorm_param_lt_one A z' hz) (nnnorm_mul_coord_le_one_mul A hG z' j hz) (coeffBounded_of_mem_axisRing A hf) 0

theorem exists_num_den_mem_axisRing (f : L) : ∃ n d : L, (n : Ω) ∈ A.Sg ∧ (d : Ω) ∈ A.Sg ∧ (d : Ω) ≠ 0 ∧ f * d = n := by
  obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
  have hBS : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have : x ∈ centerLocalization (normValuation Ω) B := mem_centerLocalization_of_mem hx
    rw [← hS] at this
    exact this
  obtain ⟨g, hg, h, hh, hfe⟩ := (hB.2.2 f).1 f.2
  by_cases h0 : h = 0
  · refine ⟨0, 1, by simp, by simp, by simp, ?_⟩
    ext
    simp [hfe, h0]
  · refine ⟨⟨g, IsAffineModel.le_toSubalgebra hB hg⟩, ⟨h, IsAffineModel.le_toSubalgebra hB hh⟩, hBS g hg, hBS h hh, h0, ?_⟩
    ext
    simp [hfe, h0]

end
end BoundedCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
