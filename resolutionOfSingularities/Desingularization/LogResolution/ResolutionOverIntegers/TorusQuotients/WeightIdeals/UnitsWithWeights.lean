import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousUnitQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}

theorem isUnitIn_mul {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_one : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_zpow {x : K} (hx : IsUnitIn R x) (n : ℤ) : IsUnitIn R (x ^ n) := by
  have hpow : ∀ m : ℕ, IsUnitIn R (x ^ m) := by
    intro m
    induction m with
    | zero => simpa using isUnitIn_one
    | succ m ih => rw [pow_succ]; exact isUnitIn_mul ih hx
  rcases n with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact hpow n
  · rw [zpow_negSucc]
    exact isUnitIn_inv (hpow (n + 1))

theorem isUnitIn_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_div {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact isUnitIn_mul hx (isUnitIn_inv hy)

theorem IsUpwardClosed.mono {R S : Subalgebra k K} (h : R ≤ S) {x : K} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem zpow_mem_of_isUnitIn {x : K} (h : IsUnitIn R x) (z : ℤ) : x ^ z ∈ R := (isUnitIn_zpow h z).1

end

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K'']
  [Algebra K' K''] [IsScalarTower k K' K''] {T : K''}

theorem hasWeight_mul (hT : T ≠ 0) {l m : ℤ} {x y : K''} (hx : HasWeight (K' := K') T l x)
    (hy : HasWeight (K' := K') T m y) : HasWeight (K' := K') T (l + m) (x * y) := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ hT]; ring⟩

theorem hasWeight_inv {l : ℤ} {x : K''} (hx : HasWeight (K' := K') T l x) : HasWeight (K' := K') T (-l) x⁻¹ := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g⁻¹, by rw [mul_inv, map_inv₀, zpow_neg]⟩

theorem hasWeight_zpow (hT : T ≠ 0) {l : ℤ} {x : K''} (hx : HasWeight (K' := K') T l x) (n : ℤ) :
    HasWeight (K' := K') T (l * n) (x ^ n) := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g ^ n, by rw [map_zpow₀, mul_zpow, ← zpow_mul]⟩

theorem hasWeight_prod (hT : T ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → K'') (l : ι → ℤ)
    (h : ∀ i ∈ s, HasWeight (K' := K') T (l i) (f i)) :
    HasWeight (K' := K') T (∑ i ∈ s, l i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hasWeight_mul hT (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasWeight_div (hT : T ≠ 0) {l m : ℤ} {x y : K''} (hx : HasWeight (K' := K') T l x)
    (hy : HasWeight (K' := K') T m y) : HasWeight (K' := K') T (l + -m) (x / y) := by
  rw [div_eq_mul_inv]
  exact hasWeight_mul hT hx (hasWeight_inv hy)

theorem hasWeight_zero_iff {x : K''} : HasWeight (K' := K') T 0 x ↔ ∃ g : K', x = algebraMap K' K'' g := by
  simp [HasWeight]

theorem mem_weightZeroPart_iff {k : Type u} [CommRing k] [Algebra k K'] [Algebra k K''] [IsScalarTower k K' K'']
    {A : Subalgebra k K''} {x : K''} : x ∈ weightZeroPart (K' := K') A ↔ x ∈ A ∧ HasWeight (K' := K') T 0 x := by
  rw [hasWeight_zero_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hg, g, rfl⟩
  · rintro ⟨hx, g, rfl⟩
    exact ⟨g, hx, rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
