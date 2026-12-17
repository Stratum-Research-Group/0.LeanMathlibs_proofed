import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TorusSeries
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.UnitMonomials
open scoped BigOperators
section
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_one {R : Subalgebra k K} : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (1 : K) :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R a) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R a) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_zpow {R : Subalgebra k K} {a : K} (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R a) (n : ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (a ^ n) := by
  have hN : ∀ m : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (a ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_one
    | succ m ih => rw [pow_succ]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_mul ih ha
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hN m
  | negSucc m => rw [zpow_negSucc]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_inv (hN _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (f i)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_eq_prod_zpow {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a = ∏ i, (e i : K) ^ a i := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial, Units.coe_prod]; simp [Units.val_zpow_eq_zpow_val]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_mul {r : ℕ} (v e : Fin r → Kˣ) (a : Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (v * e) a = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_eq_prod_zpow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_eq_prod_zpow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_eq_prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, Units.val_mul, mul_zpow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a ≠ 0 := Units.ne_zero _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_unitMonomial {R : Subalgebra k K} {r : ℕ} (v : Fin r → Kˣ) (hv : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (v i : K))
    (a : Fin r → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial v a) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.unitMonomial_eq_prod_zpow]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_prod _ _ fun i _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.isUnitIn_zpow (hv i) _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.spanIn_singleton_mul_of_isUnitIn {R : Subalgebra k K} {u x : K} (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R u) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {u * x} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {x} := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : u * x = (⟨u, hu.1⟩ : R) • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : x = (⟨u⁻¹, hu.2.2⟩ : R) • (u * x) := by
      change x = u⁻¹ * (u * x)
      rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
    have h := Submodule.smul_mem (Submodule.span R ({u * x} : Set K)) (⟨u⁻¹, hu.2.2⟩ : R)
      (Submodule.subset_span (Set.mem_singleton _))
    rwa [← e] at h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.radicalIn_singleton_mul_of_isUnitIn {R : Subalgebra k K} {u x : K} (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R u) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {u * x} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {x} := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.spanIn_singleton_mul_of_isUnitIn hu]

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogCoordinateTwist.UnitMonomials
