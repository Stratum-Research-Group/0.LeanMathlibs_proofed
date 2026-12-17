import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ApproximationError
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma linearPart_eq (f : Fin j → series j P) : linearPart f = constantCoeff (jacobian f) := by
  unfold linearPart jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv]
  simp

lemma norm_linearPart_le {f : Fin j → series j P} (h : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f m)) : ‖linearPart f‖ ≤ 1 := by
  rw [linearPart_eq]
  exact norm_constantCoeff_le_of_isIntegral (isIntegral_jacobian h)

lemma linearPart_comp [CompleteSpace P] {τ σ' : Fin j → series j P} (hτ : IsAdmissible τ)
    (h0 : ∀ m, constantCoeff (τ m) = 0) (hσ : IsAdmissible σ') : linearPart (comp τ σ') = linearPart σ' * linearPart τ := by
  obtain ⟨ρ', h0', h1', hτ', hσ'', -⟩ := exists_admissible_retraction hτ hσ (zero_mem_domain (P := P))
  rw [linearPart_eq, linearPart_eq, linearPart_eq]
  show constantCoeff (jacobian fun a => comparison τ (σ' a)) = _
  rw [jacobian_comp hτ' hσ'' h0' h1', map_mul,
    constantCoeff_comp hτ (hasBoundedCoeffs_of_hasIntegralCoeffs (isIntegral_jacobian fun m => (hσ m).1))]
  have hz : (fun m => constantCoeff (τ m)) = (0 : Fin j → P) := funext h0
  rw [hz, evalAt_zero]

lemma isIntegral_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (C c : series j P) := fun I => by
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

lemma isAutomorphism_id : IsAutomorphism (identity : Fin j → series j P) := by
  have e : (identity : Fin j → series j P) = fun m => X m := rfl
  refine ⟨fun m => ⟨hasIntegralCoeffs_X m, by simp [identity]⟩, ?_⟩
  rw [e, jacobian_X]
  simp

lemma automorphism_id_eq : autIdentityComponent (fun m => X m : Fin j → series j P) :=
  ⟨isAutomorphism_id, fun m => constantCoeff_X m⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ)

lemma coeff_eq_of_root (hp : p ≠ 0) (a m : Fin j) (π : P) : constantCoeff (artinSchreier p a π m) = 0 := by
  unfold artinSchreier
  split_ifs <;> simp [constantCoeff_X, zero_pow hp]

lemma adjoin_root_eq (hp : p ≠ 0) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) : IsAdmissible (artinSchreier p a π) := by
  intro m
  refine ⟨?_, by rw [coeff_eq_of_root p hp]; simp⟩
  unfold artinSchreier
  split_ifs
  · exact (integralSubring j P).sub_mem ((integralSubring j P).pow_mem (hasIntegralCoeffs_X m) _)
      ((integralSubring j P).mul_mem (isIntegral_C (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ))
        (hasIntegralCoeffs_X m))
  · exact hasIntegralCoeffs_X m

lemma charP_powerSeries [CharP P p] : CharP (series j P) p :=
  charP_of_injective_algebraMap (algebraMap P (series j P)).injective p

lemma derivative_X (b m : Fin j) : pairing b (X m : series j P) = if b = m then 1 else 0 := by
  classical
  rw [pderiv_eq, pderiv_X]
  split_ifs <;> simp_all

lemma derivative_root [Fact p.Prime] [CharP P p] (a b m : Fin j) (π : P) :
    pairing b (artinSchreier p a π m) = if b = m then (if m = a then -C (π ^ (p - 1)) else 1) else 0 := by
  classical
  have := charP_powerSeries (j := j) (P := P) p
  by_cases h : m = a
  · subst h
    rw [show artinSchreier p m π m = X m ^ p - C (π ^ (p - 1)) * X m by simp [artinSchreier], pderiv_eq, map_sub,
      Derivation.leibniz, pderiv_pow, pderiv_C, ← pderiv_eq, derivative_X]
    simp only [CharP.cast_eq_zero, zero_mul, smul_eq_mul]
    split_ifs <;> simp_all
  · rw [show artinSchreier p a π m = X m by simp [artinSchreier, h], derivative_X]
    simp [h]

lemma jacobian_root [Fact p.Prime] [CharP P p] (a : Fin j) (π : P) :
    jacobian (artinSchreier p a π) = -C (π ^ (p - 1)) := by
  classical
  unfold jacobian
  have hm : (Matrix.of fun m b => pairing b (artinSchreier p a π m)) =
      Matrix.diagonal (fun m => if m = a then -C (π ^ (p - 1)) else 1) := by
    ext m b
    rw [Matrix.of_apply, derivative_root, Matrix.diagonal_apply]
    by_cases h : m = b
    · subst h
      simp
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [hm, Matrix.det_diagonal]
  simp [Finset.prod_ite_eq']

lemma linearPart_root [Fact p.Prime] [CharP P p] (a : Fin j) (π : P) :
    linearPart (artinSchreier p a π) = -π ^ (p - 1) := by
  rw [linearPart_eq, jacobian_root, map_neg, constantCoeff_C]

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction
