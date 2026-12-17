import Desingularization.SemistableReduction.StableCharts.GaussNormLinearFactors
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ScaledCoeffsInChartIffBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : C.R)

structure ChartSeriesExpansion where
  hSg : (A.Sg : Set Ω) ⊆ C.R
  hα : ScaledCoeffsInChart A C (z : Ω)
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
namespace ChartSeriesExpansion
variable {A C z} (D : ChartSeriesExpansion A C z)

theorem denominator_ne_zero : (D.b : Ω) ≠ 0 := D.hbM.ne_zero
theorem normalizer_ne_zero : (D.μ : Ω) ≠ 0 := D.hμ.ne_zero

def normalizedWitnessCoeff (e : ℕ) : C.R := ⟨_, D.hu e⟩
def denominatorNormalizedCoeff (e : ℕ) : C.R := ⟨normalizedCoeff A (z : Ω) D.b e, (normalizedCoeffsMem_of_isMonomial A C (z : Ω) D.hα D.b D.hbM).2 e⟩
def denominatorInRing : C.R := ⟨D.b, D.hSg D.hbSg⟩
def numeratorInRing : C.R := ⟨((D.g * D.b : L) : Ω), D.hSg D.hnSg⟩
def numeratorCoeff (e : ℕ) : C.R := ⟨A.coeff e (D.g * D.b), D.hSg (A.Sg_co _ e D.hnSg)⟩
def denominatorCoeff (e : ℕ) : C.R := ⟨A.coeff e D.b, D.hSg (A.Sg_co _ e D.hbSg)⟩

noncomputable def normalizedScaledCoeff (e : ℕ) : Ω := (z : Ω) ^ e * A.coeff e (D.g * D.b) / (D.b * D.μ)

theorem normalizedScaledCoeff_eq_convolution (e : ℕ) : D.normalizedScaledCoeff e = convolution (fun e => (D.normalizedWitnessCoeff e : Ω)) (fun e => (D.denominatorNormalizedCoeff e : Ω)) e := by
  unfold normalizedScaledCoeff convolution normalizedWitnessCoeff denominatorNormalizedCoeff normalizedCoeff
  simp only
  rw [coeff_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hb := D.denominator_ne_zero
  have hμ := D.normalizer_ne_zero
  rw [← hp, pow_add]
  field_simp

def convolvedCoeff (e : ℕ) : C.R := ⟨D.normalizedScaledCoeff e, by
  rw [normalizedScaledCoeff_eq_convolution]; exact convolution_mem C.R (fun e => (D.normalizedWitnessCoeff e).2) (fun e => (D.denominatorNormalizedCoeff e).2) e⟩

def remainderCoeff (e : ℕ) : C.R := D.convolvedCoeff e - D.normalizedWitnessCoeff 0 * D.denominatorNormalizedCoeff e

theorem numeratorCoeff_mul_pow (e : ℕ) : D.numeratorCoeff e * z ^ e = D.denominatorInRing * D.μ * D.convolvedCoeff e := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, numeratorCoeff, denominatorInRing, convolvedCoeff, normalizedScaledCoeff]
  have hb := D.denominator_ne_zero
  have hμ := D.normalizer_ne_zero
  field_simp

theorem denominatorCoeff_mul_pow (e : ℕ) : D.denominatorCoeff e * z ^ e = D.denominatorInRing * D.denominatorNormalizedCoeff e := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, denominatorCoeff, denominatorInRing, denominatorNormalizedCoeff, normalizedCoeff]
  have hb := D.denominator_ne_zero
  field_simp

theorem witnessInRing_eq : D.gR = D.μ * D.normalizedWitnessCoeff 0 := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, normalizedWitnessCoeff, pow_zero, one_mul, coeff_zero, D.hg]
  have hμ := D.normalizer_ne_zero
  field_simp

theorem numeratorInRing_eq : D.numeratorInRing = D.gR * D.denominatorInRing := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, numeratorInRing, denominatorInRing, D.hg, IntermediateField.coe_mul]

theorem denominatorNormalizedCoeff_zero : D.denominatorNormalizedCoeff 0 = 1 := by
  apply Subtype.ext
  simp only [denominatorNormalizedCoeff]
  rw [normalizedCoeff_zero A _ _ D.denominator_ne_zero]
  rfl

end ChartSeriesExpansion
end
end ScaledCoeffsInChartIffBall
end Desingularization.SemistableReduction.FormalFlows
