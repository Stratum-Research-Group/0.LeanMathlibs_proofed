import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussNormLinearFactors
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

structure BallWitnessData where
  hSg : (A.Sg : Set Ω) ⊆ C.R
  hα : FlowCoeffsIntegral A C (z : Ω)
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
namespace BallWitnessData
variable {A C z} (D : BallWitnessData A C z)

theorem denominator_ne_zero : (D.b : Ω) ≠ 0 := D.hbM.ne_zero
theorem normalizer_ne_zero : (D.μ : Ω) ≠ 0 := D.hμ.ne_zero

def normalizedWitnessCoeff (e : ℕ) : C.R := ⟨_, D.hu e⟩
def normalizedDenominatorCoeff (e : ℕ) : C.R := ⟨normalizedCoeff A (z : Ω) D.b e, (normalizedCoeffsMemRing_of_isMonomial A C (z : Ω) D.hα D.b D.hbM).2 e⟩
def denominatorInRing : C.R := ⟨D.b, D.hSg D.hbSg⟩
def productInRing : C.R := ⟨((D.g * D.b : L) : Ω), D.hSg D.hnSg⟩
def productCoeff (e : ℕ) : C.R := ⟨A.coeff e (D.g * D.b), D.hSg (A.Sg_co _ e D.hnSg)⟩
def denominatorCoeff (e : ℕ) : C.R := ⟨A.coeff e D.b, D.hSg (A.Sg_co _ e D.hbSg)⟩

noncomputable def normalizedProductCoeffValue (e : ℕ) : Ω := (z : Ω) ^ e * A.coeff e (D.g * D.b) / (D.b * D.μ)

theorem normalizedProductCoeffValue_eq (e : ℕ) : D.normalizedProductCoeffValue e = convolution (fun e => (D.normalizedWitnessCoeff e : Ω)) (fun e => (D.normalizedDenominatorCoeff e : Ω)) e := by
  unfold normalizedProductCoeffValue convolution normalizedWitnessCoeff normalizedDenominatorCoeff normalizedCoeff
  simp only
  rw [coeff_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hb := D.denominator_ne_zero
  have hμ := D.normalizer_ne_zero
  rw [← hp, pow_add]
  field_simp

def normalizedProductCoeff (e : ℕ) : C.R := ⟨D.normalizedProductCoeffValue e, by
  rw [normalizedProductCoeffValue_eq]; exact convolution_mem C.R (fun e => (D.normalizedWitnessCoeff e).2) (fun e => (D.normalizedDenominatorCoeff e).2) e⟩

def differenceCoeff (e : ℕ) : C.R := D.normalizedProductCoeff e - D.normalizedWitnessCoeff 0 * D.normalizedDenominatorCoeff e

theorem productCoeff_mul_pow (e : ℕ) : D.productCoeff e * z ^ e = D.denominatorInRing * D.μ * D.normalizedProductCoeff e := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, productCoeff, denominatorInRing, normalizedProductCoeff, normalizedProductCoeffValue]
  have hb := D.denominator_ne_zero
  have hμ := D.normalizer_ne_zero
  field_simp

theorem denominatorCoeff_mul_pow (e : ℕ) : D.denominatorCoeff e * z ^ e = D.denominatorInRing * D.normalizedDenominatorCoeff e := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, denominatorCoeff, denominatorInRing, normalizedDenominatorCoeff, normalizedCoeff]
  have hb := D.denominator_ne_zero
  field_simp

theorem witnessInRing_eq : D.gR = D.μ * D.normalizedWitnessCoeff 0 := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, normalizedWitnessCoeff, pow_zero, one_mul, coeff_zero_apply, D.hg]
  have hμ := D.normalizer_ne_zero
  field_simp

theorem productInRing_eq : D.productInRing = D.gR * D.denominatorInRing := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, productInRing, denominatorInRing, D.hg, IntermediateField.coe_mul]

theorem normalizedDenominatorCoeff_zero : D.normalizedDenominatorCoeff 0 = 1 := by
  apply Subtype.ext
  simp only [normalizedDenominatorCoeff]
  rw [normalizedCoeff_apply_zero A _ _ D.denominator_ne_zero]
  rfl

end BallWitnessData
end
end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
