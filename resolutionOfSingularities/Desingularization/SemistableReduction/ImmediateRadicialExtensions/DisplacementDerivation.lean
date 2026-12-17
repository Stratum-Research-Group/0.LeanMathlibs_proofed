import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SubstitutionDifferenceOperator
open MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.NonarchimedeanAnalysis.DividedDifferenceStructure

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (π : P)

noncomputable def displacementCoeff (m : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := C π⁻¹ * (τ m - X m)

noncomputable def displacementDerivation : Derivation P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  ∑ c, displacementCoeff τ π c • MvPowerSeries.pderiv (R := P) c

lemma displacementDerivation_apply (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : displacementDerivation τ π f = ∑ c, displacementCoeff τ π c * MvPowerSeries.pderiv (R := P) c f := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := P) (A := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (M := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun c => displacementCoeff τ π c • MvPowerSeries.pderiv (R := P) c) Finset.univ) f
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply,
    smul_eq_mul] at h
  exact h

lemma displacementDerivation_X (m : Fin j) : displacementDerivation τ π (X m) = displacementCoeff τ π m := by
  rw [displacementDerivation_apply]
  simp [MvPowerSeries.pderiv_X, Pi.single_apply]

lemma displacementDerivation_C (a : P) : displacementDerivation τ π (C a) = 0 := by
  rw [displacementDerivation_apply]
  simp

lemma isIntegral_displacementCoeff [CompleteSpace P] (hπ0 : π ≠ 0) (hτi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (displacementCoeff τ π m) := by
  obtain ⟨-, -, R, hR, hRe⟩ := isIntegralPerturbation_X_of_supNorm_sub_le π hπ0 hτi hd m
  have hEq : displacementCoeff τ π m = R := by
    unfold displacementCoeff
    rw [hRe, add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hπ0, map_one, one_mul]
  rw [hEq]
  exact hR

lemma isIntegral_displacementDerivation [CompleteSpace P] (hπ0 : π ≠ 0) (hτi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (displacementDerivation τ π f) := by
  rw [displacementDerivation_apply]
  refine fun I => (norm_coeff_sum_le _ _ zero_le_one (fun c _ K => ?_) I)
  refine Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul (isIntegral_displacementCoeff τ π hπ0 hτi hd c) ?_ K
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv hf c

def IsSecondOrderPerturbation (x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs y ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (displacementDerivation τ π y) ∧ ∃ R, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs R ∧ x = y + C π * displacementDerivation τ π y + C (π ^ 2) * R

lemma IsSecondOrderPerturbation.mul (hπ : ‖π‖ ≤ 1) {x y x' y' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsSecondOrderPerturbation τ π x y)
    (h' : IsSecondOrderPerturbation τ π x' y') :
    IsSecondOrderPerturbation τ π (x * x') (y * y') := by
  obtain ⟨hy, hdy, R, hR, rfl⟩ := h
  obtain ⟨hy', hdy', R', hR', rfl⟩ := h'
  have hc : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C π : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C hπ
  have hc2 : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C (π ^ 2) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
    Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_C (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ)
  refine ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hy hy', ?_, displacementDerivation τ π y * displacementDerivation τ π y' + y * R' + R * y' +
    C π * (displacementDerivation τ π y * R' + R * displacementDerivation τ π y') + C (π ^ 2) * (R * R'), ?_, ?_⟩
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hy hdy') (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hy' hdy)
  · exact Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hdy hdy') (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hy hR'))
      (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hR hy')) (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hc (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_add (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hdy hR') (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hR hdy'))))
      (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hc2 (Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_mul hR hR'))
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_pow]
    ring

lemma IsSecondOrderPerturbation.one : IsSecondOrderPerturbation τ π (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) 1 :=
  ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_one, by rw [Derivation.map_one_eq_zero]; exact fun I => by simp, 0, fun I => by simp,
    by rw [Derivation.map_one_eq_zero]; ring⟩

lemma IsSecondOrderPerturbation.pow (hπ : ‖π‖ ≤ 1) {x y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsSecondOrderPerturbation τ π x y) (n : ℕ) :
    IsSecondOrderPerturbation τ π (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using IsSecondOrderPerturbation.one τ π
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul τ π hπ h

lemma IsSecondOrderPerturbation.prod (hπ : ‖π‖ ≤ 1) {ι : Type*} (s : Finset ι) (x y : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (h : ∀ i ∈ s, IsSecondOrderPerturbation τ π (x i) (y i)) : IsSecondOrderPerturbation τ π (∏ i ∈ s, x i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsSecondOrderPerturbation.one τ π
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul τ π hπ
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isSecondOrderPerturbation_monomialSubst [CompleteSpace P] (hπ0 : π ≠ 0) (hπ : ‖π‖ ≤ 1) (hτi : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m))
    (hd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (τ m - X m) ≤ ‖π‖) (I : Fin j →₀ ℕ) :
    IsSecondOrderPerturbation τ π (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Finsupp.prod
  refine IsSecondOrderPerturbation.prod τ π hπ _ _ _ fun m _ => IsSecondOrderPerturbation.pow τ π hπ ?_ _
  refine ⟨Desingularization.NonarchimedeanAnalysis.IntegralPerturbation.hasIntegralCoeffs_X m, ?_, 0, fun I => by simp, ?_⟩
  · rw [displacementDerivation_X]
    exact isIntegral_displacementCoeff τ π hπ0 hτi hd m
  · rw [displacementDerivation_X, displacementCoeff, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ0, map_one, one_mul]
    ring

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.DifferenceOperators
