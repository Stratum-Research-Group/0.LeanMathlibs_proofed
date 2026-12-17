import Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness.DilatationData.PointLifts
universe u

namespace Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness

open Desingularization.FunctorialResolution.FormalTubes MvPolynomial

noncomputable section

attribute [local irreducible] Desingularization.FunctorialResolution.FormalTubes.dilatation

namespace DilatationData

variable {k F : Type u} [Field k] [CommRing F] [Algebra k F] (D : DilatationData k F)

lemma aeval_const_coordinate (q : MvPolynomial (Fin D.numBaseVars) k) :
    aeval (fun l => (C (D.baseMap (X l)) : D.TargetPolynomialRing)) q = C (D.baseMap q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

private lemma taylor_aux {n : ℕ} {S : Type*} [CommRing S] [Algebra k S] (a y : Fin n → S) (s : S)
    (p : MvPolynomial (Fin n) k) :
    ∃ R : S, aeval (fun l => a l + s * y l) p =
      aeval a p + s * ∑ l, aeval a (pderiv l p) * y l + s ^ 2 * R := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨R₁, h₁⟩ := hp
    obtain ⟨R₂, h₂⟩ := hq
    refine ⟨R₁ + R₂, ?_⟩
    simp only [map_add, h₁, h₂, Finset.sum_add_distrib, add_mul]
    ring
  | mul_X p j hp =>
    obtain ⟨R, hR⟩ := hp
    have hsum : ∑ l, aeval a (pderiv l (p * X j)) * y l =
        (∑ l, aeval a (pderiv l p) * y l) * a j + aeval a p * y j := by
      simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_comm]
      simp only [mul_add, Finset.sum_add_distrib, apply_ite (aeval a), map_zero, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine ⟨R * (a j + s * y j) + (∑ l, aeval a (pderiv l p) * y l) * y j, ?_⟩
    rw [hsum, map_mul, map_mul, hR, aeval_X, aeval_X]
    ring

set_option maxHeartbeats 1000000 in
lemma chartMap_dilatedGenerator_expansion (h : MvPolynomial (Fin D.numBaseVars) k) {i : MvPolynomial (Fin D.numBaseVars) k} (hi : i ∈ D.definingIdeal) :
    ∃ r' : D.TargetPolynomialRing, D.chartMap h (C (D.dilatedGeneratorOfMem h (D.rename_mem_dilatationIdeal h hi))) = algebraMap D.TargetPolynomialRing (D.TargetLocalization h)
      (∑ l, C (D.baseMap (pderiv l i)) * X (some (Sum.inl l)) + X none ^ D.exponent * r') := by
  obtain ⟨R, hR⟩ := taylor_aux (k := k) (fun l => (C (D.baseMap (X l)) : D.TargetPolynomialRing))
    (fun l => X (some (Sum.inl l))) (X none ^ D.exponent) i
  refine ⟨R, ?_⟩
  have key := D.map_parameter_pow_mul_dilatedGenerator h (D.rename_mem_dilatationIdeal h hi)
    ((D.chartMap h).comp C)
  simp only [RingHom.comp_apply, localizedParameter, chartMap_C] at key
  have ht : D.parameterSubstitution D.parameterVariable = (X none : D.TargetPolynomialRing) := by
    simp [parameterSubstitution, parameterVariable]
  have hi' : D.parameterSubstitution (rename Sum.inl i) = X none ^ D.exponent *
      (∑ l, C (D.baseMap (pderiv l i)) * X (some (Sum.inl l)) + X none ^ D.exponent * R) := by
    rw [parameterSubstitution, aeval_rename, Sum.elim_comp_inl, hR, D.aeval_const_coordinate,
      D.baseMap_eq_zero_of_mem i hi]
    simp only [D.aeval_const_coordinate, map_zero, zero_add]
    ring
  rw [ht, hi', map_mul, map_pow] at key
  exact (mul_cancel_left_mem_nonZeroDivisors
    (pow_mem (D.parameter_mem_nonZeroDivisors_target h) _)).mp key

end DilatationData

end

end Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness
