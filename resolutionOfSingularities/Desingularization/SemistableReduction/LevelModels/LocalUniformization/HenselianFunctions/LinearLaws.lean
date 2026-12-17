import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SeparabilityOfSimpleRoots
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace StandardEtaleLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem apply_aeval_mem_coeffsInSubalgebra (U : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (τ : K →ₐ[k] PowerSeries K) {ι : Type*} (v : ι → K)
    (hv : ∀ i, τ (v i) ∈ coeffsInSubalgebra U) (p : MvPolynomial ι (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) :
    τ (MvPolynomial.aeval v p) ∈ coeffsInSubalgebra U := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) k K]
    intro e
    have := LawPowerSeriesCoefficients.seriesCoeff_algebraMap τ e (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) k c)
    simp only [seriesCoeff] at this
    rw [this]
    split_ifs
    · rw [← IsScalarTower.algebraMap_apply]
      exact U.algebraMap_mem c
    · exact zero_mem _
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X]
    exact mul_mem hp (hv i)

theorem single_zero_add_single_one_eq_iff (n e2 a b : ℕ) :
    (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 e2 = Finsupp.single 0 a + Finsupp.single 1 b) ↔ n = a ∧ e2 = b := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem lawCoeff_zero (c : Ω) (n e2 : ℕ) : lawCoeff c 0 n e2 = if n = 0 ∧ e2 = 0 then 1 else 0 := by
  simp only [lawCoeff, pow_zero, MvPolynomial.coeff_one]
  have : (0 : Fin 2 →₀ ℕ) = Finsupp.single 0 0 + Finsupp.single 1 0 := by simp
  rw [this]
  by_cases h : n = 0 ∧ e2 = 0
  · rw [if_pos ((single_zero_add_single_one_eq_iff _ _ _ _).2 ⟨h.1.symm, h.2.symm⟩), if_pos h]
  · rw [if_neg (fun h' => h (by have := (single_zero_add_single_one_eq_iff _ _ _ _).1 h'; omega)), if_neg h]

theorem lawCoeff_one (c : Ω) (n e2 : ℕ) : lawCoeff c 1 n e2 =
    (if n = 1 ∧ e2 = 0 then 1 else 0) + (if n = 0 ∧ e2 = 1 then 1 else 0) + c * (if n = 1 ∧ e2 = 1 then 1 else 0) := by
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) Ω) = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 0) 1 := by
    simp [MvPolynomial.X]
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) Ω) = MvPolynomial.monomial (Finsupp.single 0 0 + Finsupp.single 1 1) 1 := by
    simp [MvPolynomial.X]
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) Ω) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul]
  simp only [lawCoeff, pow_one, mul_assoc, MvPolynomial.coeff_add_apply, MvPolynomial.coeff_C_mul]
  rw [hX01, hX0, hX1]
  simp only [MvPolynomial.coeff_monomial, single_zero_add_single_one_eq_iff]
  congr 1
  · congr 1
    · by_cases h : n = 1 ∧ e2 = 0
      · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h]
    · by_cases h : n = 0 ∧ e2 = 1
      · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h]
  · by_cases h : n = 1 ∧ e2 = 1
    · rw [if_pos ⟨h.1.symm, h.2.symm⟩, if_pos h]
    · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩), if_neg h]

theorem coeff_C_add_C_mul_X (f ν : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.C f + PowerSeries.C ν * PowerSeries.X) =
      if n = 0 then f else if n = 1 then ν else 0 := by
  rcases n with _ | _ | n <;> simp [PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]

theorem satisfiesLawAt_of_eq_linear (τ : K →ₐ[k] PowerSeries K) (c f ν : K)
    (hf : τ f = PowerSeries.C f + PowerSeries.C ν * PowerSeries.X)
    (hν : τ ν = PowerSeries.C ν + PowerSeries.C (c * ν) * PowerSeries.X) : SatisfiesLawAt τ c f := by
  have cf : ∀ e, seriesCoeff τ e f = if e = 0 then (f : Ω) else if e = 1 then (ν : Ω) else 0 := by
    intro e
    simp only [seriesCoeff, hf, coeff_C_add_C_mul_X]
    split_ifs <;> rfl
  have cν : ∀ e, seriesCoeff τ e ν = if e = 0 then (ν : Ω) else if e = 1 then (c : Ω) * ν else 0 := by
    intro e
    simp only [seriesCoeff, hν, coeff_C_add_C_mul_X]
    split_ifs <;> simp
  intro n e2
  rw [Finset.sum_eq_add 0 1 zero_ne_one]
  · rw [cf, cf, if_pos rfl, if_neg one_ne_zero, if_pos rfl, lawCoeff_zero, lawCoeff_one, hf, coeff_C_add_C_mul_X]
    rcases n with _ | _ | n
    · rw [if_pos rfl, cf]
      rcases e2 with _ | _ | e2 <;> simp
    · have h1 : (if (0:ℕ) + 1 = 0 then f else if 0 + 1 = 1 then ν else 0) = ν := by simp
      rw [h1, cν]
      rcases e2 with _ | _ | e2 <;> simp [mul_comm]
    · rw [if_neg (by omega), if_neg (by omega)]
      simp [seriesCoeff]
  · intro e _ he
    rw [cf, if_neg he.1, if_neg he.2, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h
    have : n = 0 ∧ e2 = 0 := by
      rw [Finset.mem_range] at h
      omega
    rw [this.1, this.2, lawCoeff_one]
    simp

end StandardEtaleLaw
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
