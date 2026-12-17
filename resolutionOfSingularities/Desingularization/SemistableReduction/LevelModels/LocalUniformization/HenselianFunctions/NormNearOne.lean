import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HomogeneousEvalNorm
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem norm_eq_one_of_norm_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  rw [norm_eq_of_norm_sub_lt (b := 1) (by simpa using ha), norm_one]

theorem norm_mul_sub_one_lt_one {a b : Ω} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha)
  rw [norm_mul, norm_eq_one_of_norm_sub_one_lt_one ha, one_mul]
  exact hb

theorem norm_inv_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) : ‖a⁻¹ - 1‖ < 1 := by
  have h0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  rw [show a⁻¹ - 1 = -(a - 1) / a by field_simp; ring, norm_div, norm_neg, norm_eq_one_of_norm_sub_one_lt_one ha, div_one]
  exact ha

theorem norm_pow_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) (m : ℕ) : ‖a ^ m - 1‖ < 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ]; exact norm_mul_sub_one_lt_one ih ha

theorem norm_zpow_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) (m : ℤ) : ‖a ^ m - 1‖ < 1 := by
  rcases m with m | m
  · simpa using norm_pow_sub_one_lt_one ha m
  · rw [zpow_negSucc]; exact norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one ha _)

theorem norm_prod_sub_one_lt_one {ι : Type*} (s : Finset ι) {f : ι → Ω} (h : ∀ i ∈ s, ‖f i - 1‖ < 1) : ‖∏ i ∈ s, f i - 1‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact norm_mul_sub_one_lt_one (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem norm_pow_sub_pow_lt_one {a b : Ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ < 1) (m : ℕ) : ‖a ^ m - b ^ m‖ < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show a ^ (m + 1) - b ^ (m + 1) = (a ^ m - b ^ m) * a + b ^ m * (a - b) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ ‖a ^ m - b ^ m‖ * 1 := mul_le_mul_of_nonneg_left ha (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact ih
    · rw [norm_mul, norm_pow]
      calc _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hb) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hab

theorem radius_pow_ne_norm_of_mem (D : PushedEmbeddingData X L) {j : ℕ} (hj : 0 < j) {h : Ω} (hh : h ∈ K) : (D.Y.ru : ℝ) ^ j ≠ ‖h‖ := by
  intro e
  apply D.Y.indep j hj h hh
  apply NNReal.eq
  simpa using e

theorem aeval_mem_of_forall_mem {m : ℕ} {W : Fin m → Ω} (hW : ∀ i, W i ∈ K) (P : MvPolynomial (Fin m) k) :
    aeval W P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact K.algebraMap_mem c
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hW i)

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
