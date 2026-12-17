import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.RationalSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
namespace ApproximableElements
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def rationalFunctionField (F : IntermediateField k Ω) (t : Ω) : IntermediateField k Ω where
  carrier := {f | ∃ n d : Polynomial Ω, HasCoeffsIn F n ∧ HasCoeffsIn F d ∧ d.eval t ≠ 0 ∧ f = n.eval t / d.eval t}
  mul_mem' := by
    rintro _ _ ⟨n, d, hn, hd, hdt, rfl⟩ ⟨n', d', hn', hd', hdt', rfl⟩
    refine ⟨n * n', d * d', hasCoeffsIn_mul (A := F.toSubalgebra) hn hn', hasCoeffsIn_mul (A := F.toSubalgebra) hd hd',
      by rw [eval_mul]; exact mul_ne_zero hdt hdt', ?_⟩
    rw [eval_mul, eval_mul]; field_simp
  one_mem' := ⟨1, 1, hasCoeffsIn_one (A := F.toSubalgebra), hasCoeffsIn_one (A := F.toSubalgebra), by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n, d, hn, hd, hdt, rfl⟩ ⟨n', d', hn', hd', hdt', rfl⟩
    refine ⟨n * d' + n' * d, d * d', hasCoeffsIn_add (A := F.toSubalgebra) (hasCoeffsIn_mul (A := F.toSubalgebra) hn hd')
      (hasCoeffsIn_mul (A := F.toSubalgebra) hn' hd), hasCoeffsIn_mul (A := F.toSubalgebra) hd hd',
      by rw [eval_mul]; exact mul_ne_zero hdt hdt', ?_⟩
    rw [eval_add, eval_mul, eval_mul, eval_mul]; field_simp
  zero_mem' := ⟨0, 1, fun i => by simp, hasCoeffsIn_one (A := F.toSubalgebra), by simp, by simp⟩
  algebraMap_mem' c := ⟨C (algebraMap k Ω c), 1, hasCoeffsIn_C (A := F.toSubalgebra) (F.algebraMap_mem c),
    hasCoeffsIn_one (A := F.toSubalgebra), by simp, by simp⟩
  inv_mem' := by
    rintro _ ⟨n, d, hn, hd, hdt, rfl⟩
    by_cases hnt : n.eval t = 0
    · exact ⟨0, 1, fun i => by simp, hasCoeffsIn_one (A := F.toSubalgebra), by simp, by simp [hnt]⟩
    · exact ⟨d, n, hd, hn, hnt, by rw [inv_div]⟩

theorem le_rationalFunctionField (F : IntermediateField k Ω) (t : Ω) : F ≤ rationalFunctionField F t := fun y hy =>
  ⟨C y, 1, hasCoeffsIn_C (A := F.toSubalgebra) hy, hasCoeffsIn_one (A := F.toSubalgebra), by simp, by simp⟩

theorem mem_rationalFunctionField_self (F : IntermediateField k Ω) (t : Ω) : t ∈ rationalFunctionField F t :=
  ⟨X, 1, hasCoeffsIn_X (A := F.toSubalgebra), hasCoeffsIn_one (A := F.toSubalgebra), by simp, by simp⟩

theorem div_mem_localizationAtCenter {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {x y : Ω} (hx : x ∈ localizationAtCenter w B) (hy : y ∈ localizationAtCenter w B)
    (hy1 : w y = 1) : x / y ∈ localizationAtCenter w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hx
  obtain ⟨g', hg', h', hh', hh1', rfl⟩ := hy
  have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hh1; exact zero_ne_one hh1
  have hh0' : h' ≠ 0 := fun h0 => by rw [h0, map_zero] at hh1'; exact zero_ne_one hh1'
  have hg1 : w g' = 1 := by rw [map_div₀, hh1', div_one] at hy1; exact hy1
  have hg0 : g' ≠ 0 := fun h0 => by rw [h0, map_zero] at hg1; exact zero_ne_one hg1
  refine ⟨g * h', mul_mem hg hh', h * g', mul_mem hh hg', by rw [map_mul, hh1, hg1, one_mul], ?_⟩
  field_simp

theorem coeff_sum_monomial_specialization {F : IntermediateField k Ω} {t c : Ω} (hG : IsGaussVariable w F t) (R : Polynomial Ω) (j : ℕ) :
    (∑ i ∈ Finset.range (R.natDegree + 1), monomial i (specialization F t c (R.coeff i))).coeff j =
      specialization F t c (R.coeff j) := by
  classical
  rw [finsetSum_coeff]; simp only [Polynomial.coeff_monomial_apply]; rw [Finset.sum_ite_eq']
  split_ifs with hj
  · rfl
  · rw [R.coeff_eq_zero_of_natDegree_lt (by simp at hj; omega),
      specialization_eq_of_isRationalSpecialization hG (isRationalSpecialization_of_mem (F := F) (t := t) (c := c) F.zero_mem)]

theorem natDegree_sum_monomial_specialization_le {F : Set Ω} {t c : Ω} (R : Polynomial Ω) :
    (∑ i ∈ Finset.range (R.natDegree + 1), monomial i (specialization F t c (R.coeff i))).natDegree ≤ R.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_monomial_le _).trans ?_
  simp at hi; omega

end ApproximableElements
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
