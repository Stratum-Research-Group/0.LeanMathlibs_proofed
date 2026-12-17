import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.GaussNormProduct
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

structure NormalizedBetaWitness where
  hSg : (A.Sg : Set Ω) ⊆ C.R
  hα : ScaledCoeffsMemCenterRing A C (z : Ω)
  g : L
  gR : C.R
  hg : (gR : Ω) = g
  μ : C.R
  hμ : C.IsMonomial (μ : Ω)
  hu : ∀ e, (z : Ω) ^ e * A.coeff e g / μ ∈ C.R
  b : L
  hbSg : (b : Ω) ∈ A.Sg
  hbM : C.IsMonomial (b : Ω)
  hnSg : ((g * b : L) : Ω) ∈ A.Sg

noncomputable section
namespace NormalizedBetaWitness
variable {A C z} (D : NormalizedBetaWitness A C z)

theorem denominator_ne_zero : (D.b : Ω) ≠ 0 := D.hbM.ne_zero
theorem normalizer_ne_zero : (D.μ : Ω) ≠ 0 := D.hμ.ne_zero

def witnessCoeffDivNormalizer (e : ℕ) : C.R := ⟨_, D.hu e⟩
def normalizedDenominatorCoeff (e : ℕ) : C.R := ⟨normalizedCoeff A (z : Ω) D.b e, (hasNormalizedCoeffsInChart_of_isMonomial A C (z : Ω) D.hα D.b D.hbM).2 e⟩
def denominatorInChart : C.R := ⟨D.b, D.hSg D.hbSg⟩
def numeratorInChart : C.R := ⟨((D.g * D.b : L) : Ω), D.hSg D.hnSg⟩
def numeratorCoeff (e : ℕ) : C.R := ⟨A.coeff e (D.g * D.b), D.hSg (A.Sg_co _ e D.hnSg)⟩
def denominatorCoeff (e : ℕ) : C.R := ⟨A.coeff e D.b, D.hSg (A.Sg_co _ e D.hbSg)⟩

noncomputable def normalizedNumeratorCoeff (e : ℕ) : Ω := (z : Ω) ^ e * A.coeff e (D.g * D.b) / (D.b * D.μ)

theorem normalizedNumeratorCoeff_eq_convolution (e : ℕ) : D.normalizedNumeratorCoeff e = convolution (fun e => (D.witnessCoeffDivNormalizer e : Ω)) (fun e => (D.normalizedDenominatorCoeff e : Ω)) e := by
  unfold normalizedNumeratorCoeff convolution witnessCoeffDivNormalizer normalizedDenominatorCoeff normalizedCoeff
  simp only
  rw [coeff_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hb := D.denominator_ne_zero
  have hμ := D.normalizer_ne_zero
  rw [← hp, pow_add]
  field_simp

def normalizedNumeratorCoeffInChart (e : ℕ) : C.R := ⟨D.normalizedNumeratorCoeff e, by
  rw [normalizedNumeratorCoeff_eq_convolution]; exact convolution_mem C.R (fun e => (D.witnessCoeffDivNormalizer e).2) (fun e => (D.normalizedDenominatorCoeff e).2) e⟩

def witnessPolyCoeff (e : ℕ) : C.R := D.normalizedNumeratorCoeffInChart e - D.witnessCoeffDivNormalizer 0 * D.normalizedDenominatorCoeff e

theorem numeratorCoeff_mul_pow (e : ℕ) : D.numeratorCoeff e * z ^ e = D.denominatorInChart * D.μ * D.normalizedNumeratorCoeffInChart e := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, numeratorCoeff, denominatorInChart, normalizedNumeratorCoeffInChart, normalizedNumeratorCoeff]
  have hb := D.denominator_ne_zero
  have hμ := D.normalizer_ne_zero
  field_simp

theorem denominatorCoeff_mul_pow (e : ℕ) : D.denominatorCoeff e * z ^ e = D.denominatorInChart * D.normalizedDenominatorCoeff e := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, denominatorCoeff, denominatorInChart, normalizedDenominatorCoeff, normalizedCoeff]
  have hb := D.denominator_ne_zero
  field_simp

theorem witnessInChart_eq : D.gR = D.μ * D.witnessCoeffDivNormalizer 0 := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, witnessCoeffDivNormalizer, pow_zero, one_mul, coeff_zero_eq_self, D.hg]
  have hμ := D.normalizer_ne_zero
  field_simp

theorem numeratorInChart_eq : D.numeratorInChart = D.gR * D.denominatorInChart := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, numeratorInChart, denominatorInChart, D.hg, IntermediateField.coe_mul]

theorem normalizedDenominatorCoeff_zero : D.normalizedDenominatorCoeff 0 = 1 := by
  apply Subtype.ext
  simp only [normalizedDenominatorCoeff]
  rw [normalizedCoeff_apply_zero A _ _ D.denominator_ne_zero]
  rfl

end NormalizedBetaWitness
end
end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
