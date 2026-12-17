import Desingularization.LogResolution.TorusFamilies.TorificCharts
import Desingularization.LogResolution.TorusFamilies.ComapSpec
import Desingularization.LogResolution.TorusFamilies.GradingByPowers
open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {μ : K'}

theorem hasPowerWeight_mul (hμ : μ ≠ 0) {a b : ℤ} {x y : K'} (hx : HasPowerWeight i μ a x) (hy : HasPowerWeight i μ b y) :
    HasPowerWeight i μ (a + b) (x * y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  refine ⟨g * g', ?_⟩
  rw [map_mul, zpow_add₀ hμ]
  ring

theorem hasPowerWeight_inv {a : ℤ} {x : K'} (hx : HasPowerWeight i μ a x) : HasPowerWeight i μ (-a) x⁻¹ := by
  obtain ⟨g, rfl⟩ := hx
  refine ⟨g⁻¹, ?_⟩
  rw [mul_inv, map_inv₀, zpow_neg]

theorem hasPowerWeight_one : HasPowerWeight i μ 0 (1 : K') := ⟨1, by simp⟩

theorem hasPowerWeight_zero (a : ℤ) : HasPowerWeight i μ a (0 : K') := ⟨0, by simp⟩

theorem hasPowerWeight_zero_map (f : K) : HasPowerWeight i μ 0 (i f) := ⟨f, by simp⟩

theorem hasPowerWeight_add {a : ℤ} {x y : K'} (hx : HasPowerWeight i μ a x) (hy : HasPowerWeight i μ a y) : HasPowerWeight i μ a (x + y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  refine ⟨g + g', ?_⟩
  rw [map_add]
  ring

theorem hasPowerWeight_neg {a : ℤ} {x : K'} (hx : HasPowerWeight i μ a x) : HasPowerWeight i μ a (-x) := by
  obtain ⟨g, rfl⟩ := hx
  refine ⟨-g, ?_⟩
  rw [map_neg]
  ring

theorem hasPowerWeight_sub {a : ℤ} {x y : K'} (hx : HasPowerWeight i μ a x) (hy : HasPowerWeight i μ a y) : HasPowerWeight i μ a (x - y) := by
  rw [sub_eq_add_neg]
  exact hasPowerWeight_add i hx (hasPowerWeight_neg i hy)

theorem hasPowerWeight_pow (hμ : μ ≠ 0) {a : ℤ} {x : K'} (hx : HasPowerWeight i μ a x) (n : ℕ) : HasPowerWeight i μ (n * a) (x ^ n) := by
  induction n with
  | zero => simpa using hasPowerWeight_one i
  | succ n ih =>
    rw [pow_succ]
    have h := hasPowerWeight_mul i hμ ih hx
    convert h using 1
    push_cast
    ring

theorem hasPowerWeight_zpow (hμ : μ ≠ 0) {a : ℤ} {x : K'} (hx : HasPowerWeight i μ a x) (n : ℤ) : HasPowerWeight i μ (n * a) (x ^ n) := by
  rcases n with n | n
  · simpa using hasPowerWeight_pow i hμ hx n
  · rw [zpow_negSucc]
    have h := hasPowerWeight_inv i (hasPowerWeight_pow i hμ hx (n + 1))
    convert h using 1
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem hasPowerWeight_sum {ι : Type*} (s : Finset ι) {a : ℤ} (f : ι → K') (h : ∀ j ∈ s, HasPowerWeight i μ a (f j)) :
    HasPowerWeight i μ a (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPowerWeight_zero i a
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact hasPowerWeight_add i (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem hasPowerWeight_prod (hμ : μ ≠ 0) {ι : Type*} (s : Finset ι) (a : ι → ℤ) (f : ι → K')
    (h : ∀ j ∈ s, HasPowerWeight i μ (a j) (f j)) : HasPowerWeight i μ (∑ j ∈ s, a j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPowerWeight_one i
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hasPowerWeight_mul i hμ (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem hasPowerWeight_unique (ht : Transcendental i.fieldRange μ) {a b : ℤ} {x : K'} (hx0 : x ≠ 0)
    (ha : HasPowerWeight i μ a x) (hb : HasPowerWeight i μ b x) : a = b := by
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

theorem hasPowerWeight_of_mul (ht : Transcendental i.fieldRange μ) {a b : ℤ} {x y : K'} (hxy : x * y ≠ 0)
    (hx : HasPowerWeight i μ a x) (hxy' : HasPowerWeight i μ b (x * y)) (hy : IsPowerHomogeneous i μ y) : HasPowerWeight i μ (b - a) y := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  obtain ⟨c, hc⟩ := hy
  have h := hasPowerWeight_unique i ht hxy (hasPowerWeight_mul i hμ hx hc) hxy'
  have e : c = b - a := by omega
  rw [← e]
  exact hc

end Desingularization.LogResolution.Torification.HomogeneousLogCoords
