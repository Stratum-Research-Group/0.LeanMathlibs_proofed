import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {T : K''}

theorem hasWeight_mul (hT : T ≠ 0) {a b : ℤ} {x y : K''} (hx : HasWeight (K' := K') T a x) (hy : HasWeight (K' := K') T b y) :
    HasWeight (K' := K') T (a + b) (x * y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ hT]; ring⟩

theorem hasWeight_inv {a : ℤ} {x : K''} (hx : HasWeight (K' := K') T a x) : HasWeight (K' := K') T (-a) x⁻¹ := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g⁻¹, by rw [mul_inv, map_inv₀, zpow_neg]⟩

theorem hasWeight_zpow {a : ℤ} {x : K''} (hx : HasWeight (K' := K') T a x) (n : ℤ) : HasWeight (K' := K') T (n * a) (x ^ n) := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g ^ n, by rw [mul_zpow, map_zpow₀, ← zpow_mul, mul_comm a n]⟩

theorem hasWeight_pow {a : ℤ} {x : K''} (hx : HasWeight (K' := K') T a x) (n : ℕ) :
    HasWeight (K' := K') T (n * a) (x ^ n) := by
  have := hasWeight_zpow hx (n : ℤ)
  simpa using this

theorem hasWeight_one : HasWeight (K' := K') T 0 (1 : K'') := ⟨1, by simp⟩

theorem hasWeight_zero (a : ℤ) : HasWeight (K' := K') T a (0 : K'') := ⟨0, by simp⟩

theorem hasWeight_algebraMap (g : K') : HasWeight (K' := K') T 0 (algebraMap K' K'' g) := ⟨g, by simp⟩

theorem hasWeight_add {a : ℤ} {x y : K''} (hx : HasWeight (K' := K') T a x) (hy : HasWeight (K' := K') T a y) :
    HasWeight (K' := K') T a (x + y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g + g', by rw [map_add]; ring⟩

theorem hasWeight_neg {a : ℤ} {x : K''} (hx : HasWeight (K' := K') T a x) : HasWeight (K' := K') T a (-x) := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨-g, by rw [map_neg]; ring⟩

theorem hasWeight_sub {a : ℤ} {x y : K''} (hx : HasWeight (K' := K') T a x) (hy : HasWeight (K' := K') T a y) :
    HasWeight (K' := K') T a (x - y) := by
  rw [sub_eq_add_neg]
  exact hasWeight_add hx (hasWeight_neg hy)

theorem hasWeight_congr {a b : ℤ} (h : a = b) {x : K''} (hx : HasWeight (K' := K') T a x) : HasWeight (K' := K') T b x := h ▸ hx

theorem hasWeight_prod (hT : T ≠ 0) {ι : Type*} (s : Finset ι) (a : ι → ℤ) (x : ι → K'')
    (h : ∀ i ∈ s, HasWeight (K' := K') T (a i) (x i)) : HasWeight (K' := K') T (∑ i ∈ s, a i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasWeight_one (K' := K') (T := T))
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact hasWeight_mul hT (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_weightZeroPart_iff {E : Subalgebra k K''} {x : K''} : x ∈ weightZeroPart (K' := K') E ↔ x ∈ E ∧ HasWeight (K' := K') T 0 x := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨by simpa [comapBase] using hg, ⟨g, by simp⟩⟩
  · rintro ⟨hx, g, rfl⟩
    refine ⟨g, ?_, by simp⟩
    simpa [comapBase] using hx

theorem weightZeroPart_le (E : Subalgebra k K'') : weightZeroPart (K' := K') E ≤ E := by
  rintro _ ⟨g, hg, rfl⟩
  simpa [comapBase] using hg

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators
