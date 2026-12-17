import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem isUnitIn_zpow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℤ) : IsUnitIn R (x ^ n) := by
  have hp : ∀ m : ℕ, IsUnitIn R (x ^ m) := fun m => by
    induction m with
    | zero => simpa using isUnitIn_one R
    | succ m ih => rw [pow_succ]; exact isUnitIn_mul ih hx
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hp m
  · rw [zpow_neg, zpow_natCast]; exact isUnitIn_inv (hp m)

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mul_mem_spanIn {R : Subalgebra k K} {A : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R A) :
    r * x ∈ spanIn R A := by
  have := Submodule.smul_mem (Submodule.span R A) (⟨r, hr⟩ : R) (show x ∈ Submodule.span R A from hx)
  show r * x ∈ Submodule.span R A
  simpa [Subalgebra.smul_def] using this

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {A B : Set K} (h : A ⊆ spanIn R B) : spanIn R A ⊆ spanIn R B :=
  fun _ hx => Submodule.span_le.2 h hx

theorem subset_spanIn (R : Subalgebra k K) (A : Set K) : A ⊆ spanIn R A := Submodule.subset_span

theorem spanIn_subset_of_subset {R : Subalgebra k K} {A : Set K} (hA : A ⊆ R) : spanIn R A ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R A at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hA hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hy

theorem spanIn_subset_spanIn_of_le {A R : Subalgebra k K} (h : A ≤ R) (X : Set K) : spanIn A X ⊆ spanIn R X := by
  intro x hx
  change x ∈ Submodule.span A X at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact subset_spanIn R X hy
  | zero => exact (Submodule.span R X).zero_mem
  | add y z _ _ hy hz => exact (Submodule.span R X).add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def]; exact mul_mem_spanIn (h r.2) hy

theorem spanIn_eq_of_subset_of_subset {R : Subalgebra k K} {A B : Set K} (h1 : A ⊆ spanIn R B) (h2 : B ⊆ spanIn R A) :
    spanIn R A = spanIn R B :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_subset h1) (spanIn_subset_spanIn_of_subset h2)

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : LogCharts.laurentMonomial e (a + b) = LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e b := by
  simp only [LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : LogCharts.laurentMonomial e 0 = 1 := by simp [LogCharts.laurentMonomial]

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e (-a) = (LogCharts.laurentMonomial e a)⁻¹ := by
  simp only [LogCharts.laurentMonomial, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : LogCharts.laurentMonomial e (Pi.single i 1) = e i := by
  classical
  unfold LogCharts.laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a ≠ 0 := by
  unfold LogCharts.laurentMonomial; exact Units.ne_zero _

theorem laurentMonomial_div {r : ℕ} (e e' : Fin r → Kˣ) (a : Fin r → ℤ) :
    LogCharts.laurentMonomial e a / LogCharts.laurentMonomial e' a = ∏ i, ((e i : K) / (e' i : K)) ^ a i := by
  simp only [LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val, div_zpow, Finset.prod_div_distrib]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
