import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
universe u

namespace Desingularization.FunctorialResolution.JetTubes.TorusWeights

open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup

noncomputable section

variable {K : Type u} [Field K] {r L : ℕ}

abbrev TorusFunctionField (r : ℕ) (K : Type u) [Field K] : Type u := FractionRing (MvPolynomial (Fin (r + 2)) K)

abbrev torusFieldMap (r : ℕ) (K : Type u) [Field K] : MvPolynomial (Fin (r + 2)) K →+* _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K := algebraMap _ _

abbrev groupFieldMap (r L : ℕ) (K : Type u) [Field K] : MvPolynomial (Coordinate r L) K →+* _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K := algebraMap _ _

def laurentMonomial (l : Fin (r + 2) → ℤ) : _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K := ∏ i, (torusFieldMap r K (X i)) ^ (l i)

def RestrictsToTorus (z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (v : _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) : Prop :=
  ∃ P Q : MvPolynomial (Coordinate r L) K, restrictToTorus r L K Q ≠ 0 ∧ z * groupFieldMap r L K Q = groupFieldMap r L K P ∧
    restrictToTorus r L K P = v * restrictToTorus r L K Q

theorem groupFieldMap_injective : Function.Injective (groupFieldMap r L K) := by
  exact IsFractionRing.injective _ _

theorem torusFieldMap_injective : Function.Injective (torusFieldMap r K) := by
  exact IsFractionRing.injective _ _

theorem torusFieldMap_X_ne_zero (i : Fin (r + 2)) : torusFieldMap r K (X i) ≠ 0 := by
  exact (map_ne_zero_iff _ torusFieldMap_injective).mpr (MvPolynomial.X_ne_zero i)

theorem laurentMonomial_ne_zero (l : Fin (r + 2) → ℤ) : (laurentMonomial l : _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) ≠ 0 := by
  unfold laurentMonomial
  exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (torusFieldMap_X_ne_zero i)

theorem isWeight_iff {k : Type u} [Field k] [Algebra k K] (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (l : Fin (r + 2) → ℤ) (f : K) :
    IsWeightVector α l f ↔ RestrictsToTorus (α f) (algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) f * laurentMonomial l) := by
  rfl

theorem RestrictsToTorus.unique {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v v' : _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K} (h : RestrictsToTorus z v) (h' : RestrictsToTorus z v') : v = v' := by
  obtain ⟨P, Q, hQ, hz, hP⟩ := h
  obtain ⟨P', Q', hQ', hz', hP'⟩ := h'
  have key : P * Q' = P' * Q := by
    apply groupFieldMap_injective (r := r) (L := L) (K := K)
    rw [map_mul, map_mul, ← hz, ← hz']
    ring
  have := congrArg (restrictToTorus r L K) key
  rw [map_mul, map_mul, hP, hP'] at this
  have h2 : (v - v') * (restrictToTorus r L K Q * restrictToTorus r L K Q') = 0 := by
    linear_combination this
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 (mul_ne_zero hQ hQ')

theorem restrictsToTorus_polynomial (P : MvPolynomial (Coordinate r L) K) : RestrictsToTorus (groupFieldMap r L K P) (restrictToTorus r L K P) := by
  exact ⟨P, 1, by simp, by simp, by simp⟩

theorem restrictsToTorus_zero : RestrictsToTorus (0 : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (0 : _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) := by
  exact ⟨0, 1, by simp, by simp, by simp⟩

theorem RestrictsToTorus.add {z z' : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v v' : _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K} (h : RestrictsToTorus z v) (h' : RestrictsToTorus z' v') :
    RestrictsToTorus (z + z') (v + v') := by
  obtain ⟨P, Q, hQ, hz, hP⟩ := h
  obtain ⟨P', Q', hQ', hz', hP'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hQ hQ'
  · rw [map_add, map_mul, map_mul, map_mul, ← hz, ← hz']; ring
  · rw [map_add, map_mul, map_mul, map_mul, hP, hP']; ring

theorem RestrictsToTorus.mul {z z' : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v v' : _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K} (h : RestrictsToTorus z v) (h' : RestrictsToTorus z' v') :
    RestrictsToTorus (z * z') (v * v') := by
  obtain ⟨P, Q, hQ, hz, hP⟩ := h
  obtain ⟨P', Q', hQ', hz', hP'⟩ := h'
  refine ⟨P * P', Q * Q', ?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hQ hQ'
  · rw [map_mul, map_mul, ← hz, ← hz']; ring
  · rw [map_mul, map_mul, hP, hP']; ring

theorem RestrictsToTorus.inv {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v : _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K} (h : RestrictsToTorus z v) (hv : v ≠ 0) : RestrictsToTorus z⁻¹ v⁻¹ := by
  obtain ⟨P, Q, hQ, hz, hP⟩ := h
  have hrP : restrictToTorus r L K P ≠ 0 := by rw [hP]; exact mul_ne_zero hv hQ
  have hz0 : z ≠ 0 := by
    rintro rfl
    apply hrP
    have hP0 : P = 0 := by
      apply groupFieldMap_injective (r := r) (L := L) (K := K)
      rw [map_zero, ← hz, zero_mul]
    rw [hP0, map_zero]
  refine ⟨Q, P, hrP, ?_, ?_⟩
  · rw [← hz, ← mul_assoc, inv_mul_cancel₀ hz0, one_mul]
  · rw [hP, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]

theorem RestrictsToTorus.sum {ι : Type*} (s : Finset ι) {z : ι → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} {v : ι → _root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K}
    (h : ∀ i ∈ s, RestrictsToTorus (z i) (v i)) :
    RestrictsToTorus (∑ i ∈ s, z i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (restrictsToTorus_zero (r := r) (L := L) (K := K))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem evalTorus_C (a : K) : restrictToTorus r L K (C a) = algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) a := by
  unfold restrictToTorus
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem algebraMap_groupFunctionField (a : K) : algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a = groupFieldMap r L K (C a) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Coordinate r L) K), MvPolynomial.algebraMap_eq]

theorem algebraMap_torusFunctionField (a : K) : algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) a = torusFieldMap r K (C a) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin (r + 2)) K), MvPolynomial.algebraMap_eq]

theorem restrictsToTorus_algebraMap (a : K) : RestrictsToTorus (algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) a) (algebraMap K (_root_.Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusFunctionField r K) a) := by
  rw [algebraMap_groupFunctionField, ← evalTorus_C]
  exact restrictsToTorus_polynomial (C a)

end

end Desingularization.FunctorialResolution.JetTubes.TorusWeights
