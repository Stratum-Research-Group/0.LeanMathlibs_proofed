import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificGoodChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpecComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MuPowerGrading
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable (i : K →ₐ[k] K') {μ : K'}

theorem hasWeight_mul (hμ : μ ≠ 0) {a b : ℤ} {x y : K'} (hx : HasWeight i μ a x) (hy : HasWeight i μ b y) :
    HasWeight i μ (a + b) (x * y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ hμ]; ring⟩

theorem hasWeight_inv {a : ℤ} {x : K'} (hx : HasWeight i μ a x) : HasWeight i μ (-a) x⁻¹ := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g⁻¹, by rw [mul_inv, map_inv₀, zpow_neg]⟩

theorem hasWeight_one : HasWeight i μ 0 (1 : K') := ⟨1, by simp⟩

theorem hasWeight_zero (a : ℤ) : HasWeight i μ a (0 : K') := ⟨0, by simp⟩

theorem hasWeight_zero_apply (f : K) : HasWeight i μ 0 (i f) := ⟨f, by simp⟩

theorem hasWeight_add {a : ℤ} {x y : K'} (hx : HasWeight i μ a x) (hy : HasWeight i μ a y) : HasWeight i μ a (x + y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g + g', by rw [map_add]; ring⟩

theorem hasWeight_neg {a : ℤ} {x : K'} (hx : HasWeight i μ a x) : HasWeight i μ a (-x) := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨-g, by rw [map_neg]; ring⟩

theorem hasWeight_sub {a : ℤ} {x y : K'} (hx : HasWeight i μ a x) (hy : HasWeight i μ a y) : HasWeight i μ a (x - y) := by
  rw [sub_eq_add_neg]
  exact hasWeight_add i hx (hasWeight_neg i hy)

theorem hasWeight_pow (hμ : μ ≠ 0) {a : ℤ} {x : K'} (hx : HasWeight i μ a x) (n : ℕ) : HasWeight i μ (n * a) (x ^ n) := by
  induction n with
  | zero => simpa using hasWeight_one i
  | succ n ih =>
    rw [pow_succ]
    have := hasWeight_mul i hμ ih hx
    convert this using 1
    push_cast
    ring

theorem hasWeight_zpow (hμ : μ ≠ 0) {a : ℤ} {x : K'} (hx : HasWeight i μ a x) (n : ℤ) : HasWeight i μ (n * a) (x ^ n) := by
  rcases n with n | n
  · simpa using hasWeight_pow i hμ hx n
  · rw [zpow_negSucc]
    have := hasWeight_inv i (hasWeight_pow i hμ hx (n + 1))
    convert this using 1
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem hasWeight_sum {ι : Type*} (s : Finset ι) {a : ℤ} (f : ι → K') (h : ∀ j ∈ s, HasWeight i μ a (f j)) :
    HasWeight i μ a (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeight_zero i a
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact hasWeight_add i (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem hasWeight_prod (hμ : μ ≠ 0) {ι : Type*} (s : Finset ι) (a : ι → ℤ) (f : ι → K')
    (h : ∀ j ∈ s, HasWeight i μ (a j) (f j)) : HasWeight i μ (∑ j ∈ s, a j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeight_one i
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact hasWeight_mul i hμ (h b (Finset.mem_insert_self b s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eq_of_hasWeight_of_hasWeight (ht : Transcendental i.fieldRange μ) {a b : ℤ} {x : K'} (hx0 : x ≠ 0)
    (ha : HasWeight i μ a x) (hb : HasWeight i μ b x) : a = b := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  obtain ⟨g, hg⟩ := ha
  obtain ⟨g', hg'⟩ := hb
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hx0
    rw [hg]
    simp
  have e : WeightGenerators.evalLaurent i μ hμ (AddMonoidAlgebra.single a g) = WeightGenerators.evalLaurent i μ hμ (AddMonoidAlgebra.single b g') := by
    rw [WeightGenerators.evalLaurent_single, WeightGenerators.evalLaurent_single, ← hg, ← hg']
  have e2 := WeightGenerators.evalLaurent_injective i μ hμ ht e
  have := congrArg (fun φ : LaurentPolynomial K => φ.coeff a) e2
  simp only [WeightGenerators.coeff_single_self] at this
  by_contra hab
  rw [WeightGenerators.coeff_single_of_ne hab] at this
  exact hg0 this

theorem hasWeight_sub_of_mul (ht : Transcendental i.fieldRange μ) {a b : ℤ} {x y : K'} (hxy : x * y ≠ 0)
    (hx : HasWeight i μ a x) (hxy' : HasWeight i μ b (x * y)) (hy : IsWeightHomogeneous i μ y) : HasWeight i μ (b - a) y := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  obtain ⟨c, hc⟩ := hy
  have := eq_of_hasWeight_of_hasWeight i ht hxy (hasWeight_mul i hμ hx hc) hxy'
  have e : c = b - a := by omega
  rw [← e]
  exact hc

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
