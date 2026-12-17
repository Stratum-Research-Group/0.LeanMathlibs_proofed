import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
import Desingularization.SemistableReduction.SeriesFamilies.UnitDenominators
import Desingularization.SemistableReduction.SeriesFamilies.WeightPieces
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {μ : K'}

theorem hasMuWeight_mul (hμ : μ ≠ 0) {a b : ℤ} {x y : K'} (hx : HasMuWeight i μ a x) (hy : HasMuWeight i μ b y) :
    HasMuWeight i μ (a + b) (x * y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  refine ⟨g * g', ?_⟩
  rw [map_mul, zpow_add₀ hμ]
  ring

theorem hasMuWeight_inv {a : ℤ} {x : K'} (hx : HasMuWeight i μ a x) : HasMuWeight i μ (-a) x⁻¹ := by
  obtain ⟨g, rfl⟩ := hx
  refine ⟨g⁻¹, ?_⟩
  rw [mul_inv, map_inv₀, zpow_neg]

theorem hasMuWeight_one : HasMuWeight i μ 0 (1 : K') := ⟨1, by simp⟩

theorem hasMuWeight_zero (a : ℤ) : HasMuWeight i μ a (0 : K') := ⟨0, by simp⟩

theorem hasMuWeight_zero_map (f : K) : HasMuWeight i μ 0 (i f) := ⟨f, by simp⟩

theorem hasMuWeight_add {a : ℤ} {x y : K'} (hx : HasMuWeight i μ a x) (hy : HasMuWeight i μ a y) : HasMuWeight i μ a (x + y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  refine ⟨g + g', ?_⟩
  rw [map_add]
  ring

theorem hasMuWeight_neg {a : ℤ} {x : K'} (hx : HasMuWeight i μ a x) : HasMuWeight i μ a (-x) := by
  obtain ⟨g, rfl⟩ := hx
  refine ⟨-g, ?_⟩
  rw [map_neg]
  ring

theorem hasMuWeight_sub {a : ℤ} {x y : K'} (hx : HasMuWeight i μ a x) (hy : HasMuWeight i μ a y) : HasMuWeight i μ a (x - y) := by
  rw [sub_eq_add_neg]
  exact hasMuWeight_add i hx (hasMuWeight_neg i hy)

theorem hasMuWeight_pow (hμ : μ ≠ 0) {a : ℤ} {x : K'} (hx : HasMuWeight i μ a x) (n : ℕ) : HasMuWeight i μ (n * a) (x ^ n) := by
  induction n with
  | zero => simpa using hasMuWeight_one i
  | succ n ih =>
    rw [pow_succ]
    have h := hasMuWeight_mul i hμ ih hx
    convert h using 1
    push_cast
    ring

theorem hasMuWeight_zpow (hμ : μ ≠ 0) {a : ℤ} {x : K'} (hx : HasMuWeight i μ a x) (n : ℤ) : HasMuWeight i μ (n * a) (x ^ n) := by
  rcases n with n | n
  · simpa using hasMuWeight_pow i hμ hx n
  · rw [zpow_negSucc]
    have h := hasMuWeight_inv i (hasMuWeight_pow i hμ hx (n + 1))
    convert h using 1
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem hasMuWeight_sum {ι : Type*} (s : Finset ι) {a : ℤ} (f : ι → K') (h : ∀ j ∈ s, HasMuWeight i μ a (f j)) :
    HasMuWeight i μ a (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMuWeight_zero i a
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact hasMuWeight_add i (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem hasMuWeight_prod (hμ : μ ≠ 0) {ι : Type*} (s : Finset ι) (a : ι → ℤ) (f : ι → K')
    (h : ∀ j ∈ s, HasMuWeight i μ (a j) (f j)) : HasMuWeight i μ (∑ j ∈ s, a j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMuWeight_one i
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hasMuWeight_mul i hμ (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eq_of_hasMuWeight_of_ne_zero (ht : Transcendental i.fieldRange μ) {a b : ℤ} {x : K'} (hx0 : x ≠ 0)
    (ha : HasMuWeight i μ a x) (hb : HasMuWeight i μ b x) : a = b := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  obtain ⟨g, hg⟩ := ha
  obtain ⟨g', hg'⟩ := hb
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hx0
    rw [hg]
    simp
  have e : LaurentEvaluation.laurentEval i μ hμ (AddMonoidAlgebra.single a g) = LaurentEvaluation.laurentEval i μ hμ (AddMonoidAlgebra.single b g') := by
    rw [LaurentEvaluation.laurentEval_single, LaurentEvaluation.laurentEval_single, ← hg, ← hg']
  have e2 := LaurentEvaluation.laurentEval_injective i μ hμ ht e
  have h3 := congrArg (fun φ : LaurentPolynomial K => φ.coeff a) e2
  simp only [LaurentEvaluation.coeff_single_self] at h3
  by_contra hab
  rw [LaurentEvaluation.coeff_single_of_ne hab] at h3
  exact hg0 h3

theorem hasMuWeight_sub_of_mul (ht : Transcendental i.fieldRange μ) {a b : ℤ} {x y : K'} (hxy : x * y ≠ 0)
    (hx : HasMuWeight i μ a x) (hxy' : HasMuWeight i μ b (x * y)) (hy : IsMuHomogeneous i μ y) : HasMuWeight i μ (b - a) y := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  obtain ⟨c, hc⟩ := hy
  have h := eq_of_hasMuWeight_of_ne_zero i ht hxy (hasMuWeight_mul i hμ hx hc) hxy'
  have e : c = b - a := by omega
  rw [← e]
  exact hc

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
