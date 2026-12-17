import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.UnitLocusRegularityCondition
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.BoundaryEquation
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UnitMonomialRadical
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricChartNormalVariety
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.BoundaryEquationPrimality

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.UnitLocusPoints

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}

theorem not_mem_spanIn_of_isUnitIn {x w : K} (hx : x ∈ nonUnitsIn R) (hw : IsUnitIn R w) : w ∉ spanIn R {x} := by
  intro h
  obtain ⟨c, hc, e1⟩ := mem_spanIn_singleton.1 h
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [mul_zero] at e1
    exact hw.2.1 e1
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e1
    exact hw.2.1 e1
  apply hx.2
  refine ⟨hx.1, hx0, ?_⟩
  have hinv : x⁻¹ = c * w⁻¹ := by
    rw [e1, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [hinv]
  exact R.mul_mem hc hw.2.2

theorem mul_prod_pow_not_mem_spanIn_pow_succ {n : ℕ} (x : Fin n → K) (hx : ∀ j, x j ∈ R) (hx0 : ∀ j, x j ≠ 0)
    (hpr : ∀ j, IsPrimeSpanIn R (x j)) (hnu : ∀ j, x j ∈ nonUnitsIn R)
    (hna : ∀ j j', j ≠ j' → x j ∉ spanIn R {x j'}) {w : K} (hw : IsUnitIn R w) (c : Fin n → ℕ) (i : Fin n) :
    w * ∏ j, x j ^ c j ∉ spanIn R {x i ^ (c i + 1)} := by
  classical
  intro h
  obtain ⟨r, hr, e1⟩ := mem_spanIn_singleton.1 h
  set P := ∏ j ∈ Finset.univ.erase i, x j ^ c j with hP
  have hsplit : ∏ j, x j ^ c j = x i ^ c i * P :=
    (Finset.mul_prod_erase Finset.univ (fun j => x j ^ c j) (Finset.mem_univ i)).symm
  rw [hsplit] at e1
  have e2 : x i ^ c i * (w * P) = x i ^ c i * (r * x i) := by
    rw [pow_succ] at e1
    linear_combination e1
  have e3 : w * P = r * x i := mul_left_cancel₀ (pow_ne_zero _ (hx0 i)) e2
  have hPm : P ∈ R := Subalgebra.prod_mem _ fun j _ => R.pow_mem (hx j) _
  rcases hpr i w P hw.1 hPm (mem_spanIn_singleton.2 ⟨r, hr, e3⟩) with h1 | h1
  · exact not_mem_spanIn_of_isUnitIn (hnu i) hw h1
  · refine prod_notMem_spanIn_of_isPrimeSpanIn (hpr i) (hnu i) (Finset.univ.erase i) (fun j => x j ^ c j)
      (fun j _ => R.pow_mem (hx j) _) (fun j hj hm => ?_) h1
    exact hna j i (Finset.ne_of_mem_erase hj) (mem_spanIn_of_pow_mem_of_isPrimeSpanIn (hpr i) (hnu i) (hx j) _ hm)

theorem mul_prod_pow_mem_spanIn_pow_of_le {n : ℕ} (x : Fin n → K) (hx : ∀ j, x j ∈ R) {w : K} (hw : w ∈ R) (c : Fin n → ℕ) (i : Fin n)
    {k : ℕ} (hk : k ≤ c i) : w * ∏ j, x j ^ c j ∈ spanIn R {x i ^ k} := by
  classical
  have hsplit : ∏ j, x j ^ c j = x i ^ c i * ∏ j ∈ Finset.univ.erase i, x j ^ c j :=
    (Finset.mul_prod_erase Finset.univ (fun j => x j ^ c j) (Finset.mem_univ i)).symm
  refine mem_spanIn_singleton.2 ⟨w * x i ^ (c i - k) * ∏ j ∈ Finset.univ.erase i, x j ^ c j,
    R.mul_mem (R.mul_mem hw (R.pow_mem (hx i) _)) (Subalgebra.prod_mem _ fun j _ => R.pow_mem (hx j) _), ?_⟩
  rw [hsplit]
  conv_lhs => rw [← Nat.sub_add_cancel hk]
  rw [pow_add]
  ring

theorem eq_of_unit_mul_prod_pow_eq {n : ℕ} (x : Fin n → K) (hx : ∀ j, x j ∈ R) (hx0 : ∀ j, x j ≠ 0)
    (hpr : ∀ j, IsPrimeSpanIn R (x j)) (hnu : ∀ j, x j ∈ nonUnitsIn R)
    (hna : ∀ j j', j ≠ j' → x j ∉ spanIn R {x j'}) {w w' : K} (hw : IsUnitIn R w) (hw' : IsUnitIn R w')
    (c c' : Fin n → ℕ) (h : w * ∏ j, x j ^ c j = w' * ∏ j, x j ^ c' j) : c = c' := by
  funext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · apply mul_prod_pow_not_mem_spanIn_pow_succ x hx hx0 hpr hnu hna hw c i
    rw [h]
    exact mul_prod_pow_mem_spanIn_pow_of_le x hx hw'.1 c' i hlt
  · apply mul_prod_pow_not_mem_spanIn_pow_succ x hx hx0 hpr hnu hna hw' c' i
    rw [← h]
    exact mul_prod_pow_mem_spanIn_pow_of_le x hx hw.1 c i hlt

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.UnitLocusPoints
