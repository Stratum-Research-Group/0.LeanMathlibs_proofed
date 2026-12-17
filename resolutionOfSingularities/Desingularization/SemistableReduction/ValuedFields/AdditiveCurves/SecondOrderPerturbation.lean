import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.CyclicTranslation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.PrimeOrderQuotient

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (τ : Fin j → GlobalFrames.series j P) (π : P)

noncomputable def coefficientVector (m : Fin j) : GlobalFrames.series j P := C π⁻¹ * (τ m - X m)

noncomputable def difference : Derivation P (GlobalFrames.series j P) (GlobalFrames.series j P) :=
  ∑ c, coefficientVector τ π c • MvPowerSeries.pderiv (R := P) c

lemma delta_apply (f : GlobalFrames.series j P) : difference τ π f = ∑ c, coefficientVector τ π c * MvPowerSeries.pderiv (R := P) c f := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := P) (A := GlobalFrames.series j P) (M := GlobalFrames.series j P))
    (fun c => coefficientVector τ π c • MvPowerSeries.pderiv (R := P) c) Finset.univ) f
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply,
    smul_eq_mul] at h
  exact h

lemma delta_X (m : Fin j) : difference τ π (X m) = coefficientVector τ π m := by
  rw [delta_apply]
  simp [MvPowerSeries.pderiv_X, Pi.single_apply]

lemma delta_C (a : P) : difference τ π (C a) = 0 := by
  rw [delta_apply]
  simp

lemma isIntegral_constVec [CompleteSpace P] (hπ0 : π ≠ 0) (hτi : ∀ m, GlobalFrames.IsIntegral (τ m)) (hd : ∀ m, supNorm (τ m - X m) ≤ ‖π‖) (m : Fin j) :
    GlobalFrames.IsIntegral (coefficientVector τ π m) := by
  obtain ⟨-, -, R, hR, hRe⟩ := isPerturbation_automorphism π hπ0 hτi hd m
  have hcR : coefficientVector τ π m = R := by
    unfold coefficientVector
    rw [hRe, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_mul]
  rw [hcR]
  exact hR

lemma isIntegral_delta [CompleteSpace P] (hπ0 : π ≠ 0) (hτi : ∀ m, GlobalFrames.IsIntegral (τ m)) (hd : ∀ m, supNorm (τ m - X m) ≤ ‖π‖)
    {f : GlobalFrames.series j P} (hf : GlobalFrames.IsIntegral f) : GlobalFrames.IsIntegral (difference τ π f) := by
  rw [delta_apply]
  refine fun I => (norm_coeff_sum_le _ _ zero_le_one (fun c _ K => ?_) I)
  refine isIntegral_mul (isIntegral_constVec τ π hπ0 hτi hd c) ?_ K
  rw [← pderiv_eq]
  exact isIntegral_pderiv hf c

def secondOrderPerturbation (x y : GlobalFrames.series j P) : Prop :=
  GlobalFrames.IsIntegral y ∧ GlobalFrames.IsIntegral (difference τ π y) ∧ ∃ R, GlobalFrames.IsIntegral R ∧ x = y + C π * difference τ π y + C (π ^ 2) * R

lemma secondOrderPerturbation.mul (hπ : ‖π‖ ≤ 1) {x y x' y' : GlobalFrames.series j P} (h : secondOrderPerturbation τ π x y) (h' : secondOrderPerturbation τ π x' y') :
    secondOrderPerturbation τ π (x * x') (y * y') := by
  obtain ⟨hy, hdy, R, hR, rfl⟩ := h
  obtain ⟨hy', hdy', R', hR', rfl⟩ := h'
  have hc : GlobalFrames.IsIntegral (C π : GlobalFrames.series j P) := isIntegral_C hπ
  have hc2 : GlobalFrames.IsIntegral (C (π ^ 2) : GlobalFrames.series j P) :=
    isIntegral_C (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ)
  refine ⟨isIntegral_mul hy hy', ?_, difference τ π y * difference τ π y' + y * R' + R * y' +
    C π * (difference τ π y * R' + R * difference τ π y') + C (π ^ 2) * (R * R'), ?_, ?_⟩
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact isIntegral_add (isIntegral_mul hy hdy') (isIntegral_mul hy' hdy)
  · exact isIntegral_add (isIntegral_add (isIntegral_add (isIntegral_add (isIntegral_mul hdy hdy') (isIntegral_mul hy hR'))
      (isIntegral_mul hR hy')) (isIntegral_mul hc (isIntegral_add (isIntegral_mul hdy hR') (isIntegral_mul hR hdy'))))
      (isIntegral_mul hc2 (isIntegral_mul hR hR'))
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_pow]
    ring

lemma secondOrderPerturbation.one : secondOrderPerturbation τ π (1 : GlobalFrames.series j P) 1 :=
  ⟨isIntegral_one, by rw [Derivation.map_one_eq_zero]; exact fun I => by simp, 0, fun I => by simp,
    by rw [Derivation.map_one_eq_zero]; ring⟩

lemma secondOrderPerturbation.pow (hπ : ‖π‖ ≤ 1) {x y : GlobalFrames.series j P} (h : secondOrderPerturbation τ π x y) (n : ℕ) :
    secondOrderPerturbation τ π (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using secondOrderPerturbation.one τ π
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul τ π hπ h

lemma secondOrderPerturbation.prod (hπ : ‖π‖ ≤ 1) {ι : Type*} (s : Finset ι) (x y : ι → GlobalFrames.series j P)
    (h : ∀ i ∈ s, secondOrderPerturbation τ π (x i) (y i)) : secondOrderPerturbation τ π (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using secondOrderPerturbation.one τ π
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul τ π hπ
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isSecondOrderPerturbation_monomial [CompleteSpace P] (hπ0 : π ≠ 0) (hπ : ‖π‖ ≤ 1) (hτi : ∀ m, GlobalFrames.IsIntegral (τ m))
    (hd : ∀ m, supNorm (τ m - X m) ≤ ‖π‖) (I : Fin j →₀ ℕ) :
    secondOrderPerturbation τ π (SeriesComposition.monomialSet τ I) (SeriesComposition.monomialSet (fun m => X m) I) := by
  unfold SeriesComposition.monomialSet Finsupp.prod
  refine secondOrderPerturbation.prod τ π hπ _ _ _ fun m _ => secondOrderPerturbation.pow τ π hπ ?_ _
  refine ⟨isIntegral_X m, ?_, 0, fun I => by simp, ?_⟩
  · rw [delta_X]
    exact isIntegral_constVec τ π hπ0 hτi hd m
  · rw [delta_X, coefficientVector, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]
    ring

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CyclicPerturbation
