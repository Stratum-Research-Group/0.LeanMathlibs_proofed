import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.FormallyEtaleGradedLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {n : ℕ}

def UniqueMonomialExponents (R : Subalgebra k K) (xs : Finset (Fin n)) (x : Fin n → K) : Prop :=
  ∀ (a b : Fin n → ℕ) (w w' : K), (∀ i ∉ xs, a i = 0) → (∀ i ∉ xs, b i = 0) → IsUnitIn R w →
    IsUnitIn R w' → (∏ i, x i ^ a i) * w = (∏ i, x i ^ b i) * w' → a = b

theorem prod_pow_single (x : Fin n → K) (i : Fin n) (c : ℕ) : ∏ i', x i' ^ (Pi.single i c : Fin n → ℕ) i' = x i ^ c := by
  rw [Finset.prod_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero]) (by simp)]
  rw [Pi.single_eq_same]

theorem ne_zero_of_uniqueMonomialExponents {xs : Finset (Fin n)} {x : Fin n → K} (hu : UniqueMonomialExponents R xs x) : ∀ i ∈ xs, x i ≠ 0 := by
  intro i hi h0
  have h := hu (Pi.single i 1) (Pi.single i 2) 1 1
    (fun i' hi' => Pi.single_eq_of_ne (by rintro rfl; exact hi' hi) _)
    (fun i' hi' => Pi.single_eq_of_ne (by rintro rfl; exact hi' hi) _) (isUnitIn_one R) (isUnitIn_one R)
    (by rw [prod_pow_single, prod_pow_single, h0]; simp)
  have := congrFun h i
  simp at this

theorem prod_pow_ne_zero {xs : Finset (Fin n)} {x : Fin n → K} (hu : UniqueMonomialExponents R xs x) (a : Fin n → ℕ)
    (ha : ∀ i ∉ xs, a i = 0) : (∏ i, x i ^ a i) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases hi : i ∈ xs
  · exact pow_ne_zero _ (ne_zero_of_uniqueMonomialExponents hu i hi)
  · rw [ha i hi, pow_zero]; exact one_ne_zero

theorem mem_piece_of_eq_mul {j : ℕ} (G : TorusGrading k K j) {y M w : K} {e f : Fin j → ℤ} (hy : y ∈ G.pc e) (hM : M ∈ G.pc f)
    (h0 : M ≠ 0) (h : y = M * w) : w ∈ G.pc (e + -f) := by
  have : w = y * M⁻¹ := by rw [h]; field_simp
  rw [this]; exact G.mul _ _ _ _ hy (G.inv _ _ hM)

theorem exponent_eq_of_spanIn_eq_monomial_mul_unit {xs : Finset (Fin n)} {x : Fin n → K} (hu : UniqueMonomialExponents R xs x) (α : Fin n → ℕ) (hα : ∀ i ∉ xs, α i = 0)
    (y : K) (hyx : spanIn R {y} = spanIn R {∏ i, x i ^ α i}) (c : Fin n → ℕ) (hc : ∀ i ∉ xs, c i = 0) (w : K)
    (hw : IsUnitIn R w) (hy : y = (∏ i, x i ^ c i) * w) : c = α := by
  have hne := prod_pow_ne_zero hu α hα
  have e1 : (∏ i, x i ^ α i) ∈ spanIn R {y} := by rw [hyx]; exact Submodule.subset_span rfl
  have e2 : y ∈ spanIn R {∏ i, x i ^ α i} := by rw [← hyx]; exact Submodule.subset_span rfl
  obtain ⟨r, hr, hr1⟩ := mem_spanIn_singleton_iff.1 e1
  obtain ⟨r', hr', hr2⟩ := mem_spanIn_singleton_iff.1 e2
  have hrr : r * r' = 1 := by
    have : (∏ i, x i ^ α i) = (r * r') * (∏ i, x i ^ α i) := by
      calc (∏ i, x i ^ α i) = r * y := hr1
        _ = r * (r' * ∏ i, x i ^ α i) := by rw [hr2]
        _ = _ := by ring
    exact (mul_eq_right₀ hne).1 this.symm
  have hr'0 : r' ≠ 0 := right_ne_zero_of_mul_eq_one hrr
  have hU : IsUnitIn R r' := ⟨hr', hr'0, by rw [show r'⁻¹ = r from (eq_inv_of_mul_eq_one_left hrr).symm]; exact hr⟩
  exact hu c α (w * r'⁻¹) 1 hc hα (isUnitIn_mul hw ⟨hU.2.2, inv_ne_zero hr'0, by rw [inv_inv]; exact hr'⟩) (isUnitIn_one R)
    (by rw [mul_one, ← mul_assoc, ← hy, hr2]; field_simp)

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.HomogeneousAwayCharts
