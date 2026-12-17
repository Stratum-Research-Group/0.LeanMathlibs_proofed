import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart
universe u

section
variable {K : Type u} [Field K]

theorem unitMonomial_eq_prod {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a = ∏ i, ((e i : K)) ^ (a i) := by
  simp [unitMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  simp only [unitMonomial_eq_prod, Pi.add_apply]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (Units.ne_zero _) _ _

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by simp [unitMonomial_eq_prod]

theorem unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := Units.ne_zero _

theorem unitMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a - b) = unitMonomial e a / unitMonomial e b := by
  rw [eq_div_iff (unitMonomial_ne_zero e b), ← unitMonomial_add, sub_add_cancel]

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => simp [unitMonomial_zero]
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem unitMonomial_zsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℤ) (a : Fin r → ℤ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  simp only [unitMonomial_eq_prod, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_comm, zpow_mul]

theorem unitMonomial_sum {r : ℕ} (e : Fin r → Kˣ) {ι : Type*} (s : Finset ι) (f : ι → Fin r → ℤ) :
    unitMonomial e (∑ i ∈ s, f i) = ∏ i ∈ s, unitMonomial e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unitMonomial_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, unitMonomial_add, ih]

theorem unitMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : unitMonomial e (Pi.single i 1) = e i := by
  rw [unitMonomial_eq_prod, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨h.2.2, inv_ne_zero h.2.1, by rw [inv_inv]; exact h.1⟩

theorem isUnitIn_div {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x / y) := by
  rw [div_eq_mul_inv]; exact isUnitIn_mul hx (isUnitIn_inv hy)

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih h

theorem isUnitIn_zpow {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) (n : ℤ) : IsUnitIn R (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact isUnitIn_pow h m
  · rw [zpow_neg, zpow_natCast]; exact isUnitIn_inv (isUnitIn_pow h m)

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eq_zero_of_isUnitIn_unitMonomial {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (c : Fin C.r → ℤ)
    (h : IsUnitIn R (unitMonomial C.e c)) : c = 0 := by
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_eq_sub_of_closure_eq_top C.gen c
  have e : unitMonomial C.e c₁ = unitMonomial C.e (c₁ - c₂) * unitMonomial C.e c₂ := by rw [← unitMonomial_add, sub_add_cancel]
  rw [C.inj c₁ hc₁ c₂ hc₂ _ h e, sub_self]
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
