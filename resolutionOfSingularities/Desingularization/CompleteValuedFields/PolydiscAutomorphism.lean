import Desingularization.CompleteValuedFields.IntegralSeries
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma _root_.Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs.hasBoundedCoeffs {j : ℕ} {P : Type u} [NormedField P] {f : Polydisc.PolydiscSeries j P}
    (h : Polydisc.HasIntegralCoeffs f) : HasBoundedCoeffs f := ⟨1, h⟩

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma exists_isAdmissibleSubst_of_isPolydiscAutomorphism {τ : Fin j → Polydisc.PolydiscSeries j P} (hτ : Polydisc.IsPolydiscAutomorphism τ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissibleSubst ρ τ := by
  obtain ⟨ρ, h0, h1, h⟩ := exists_lt_one_forall_norm_le (a := fun m => constantCoeff (τ m)) fun m => (hτ.1 m).2
  exact ⟨ρ, h0, h1, fun m => ⟨(hτ.1 m).1, h m⟩⟩

lemma isPolydiscAutomorphism_of_isAdmissibleSubst {ρ : ℝ} (hρ1 : ρ < 1) {τ : Fin j → Polydisc.PolydiscSeries j P} (hτ : IsAdmissibleSubst ρ τ)
    (hj : ‖constantCoeff (Polydisc.jacobian τ)‖ = 1) : Polydisc.IsPolydiscAutomorphism τ :=
  ⟨fun m => ⟨(hτ m).1, (hτ m).2.trans_lt hρ1⟩, hj⟩

theorem exists_inverse_of_isPolydiscAutomorphism {τ : Fin j → Polydisc.PolydiscSeries j P} (hτ : Polydisc.IsPolydiscAutomorphism τ) :
    ∃ σ' : Fin j → Polydisc.PolydiscSeries j P, Polydisc.IsPolydiscAutomorphism σ' ∧ (∀ m, Polydisc.comp τ (σ' m) = X m) ∧
      ∀ m, Polydisc.comp σ' (τ m) = X m := by
  obtain ⟨ρ, hρ0, hρ1, hτA⟩ := exists_isAdmissibleSubst_of_isPolydiscAutomorphism hτ
  set a : Fin j → P := fun m => constantCoeff (τ m) with ha
  set τ0 : Fin j → Polydisc.PolydiscSeries j P := fun m => τ m - C (a m) with hτ0
  have hint0 : ∀ m, Polydisc.HasIntegralCoeffs (τ0 m) := fun m =>
    (integralSeries j P).sub_mem (hτA m).1 (fun I => by
      rw [coeff_C]; split_ifs
      · exact (hτA m).2.trans hρ1.le
      · simp)
  have h00 : ∀ m, constantCoeff (τ0 m) = 0 := fun m => by
    simp [hτ0, ha]
  have hlin : ∀ a' b, coeff (Finsupp.single b 1) (τ0 a') = constantCoeff (formalPartialDeriv b (τ a')) := by
    intro a' b
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv, zero_add, hτ0]
    simp [coeff_C]
  have hdet : ‖(Matrix.of fun a' b => coeff (Finsupp.single b 1) (τ0 a')).det‖ = 1 := by
    have : (Matrix.of fun a' b => coeff (Finsupp.single b 1) (τ0 a')) =
        (Matrix.of fun a' b => formalPartialDeriv b (τ a')).map constantCoeff := by
      ext a' b; rw [Matrix.of_apply, hlin]; rfl
    rw [this, show ((Matrix.of fun a' b => formalPartialDeriv b (τ a')).map constantCoeff).det =
      constantCoeff (Matrix.of fun a' b => formalPartialDeriv b (τ a')).det from (RingHom.map_det _ _).symm]
    exact hτ.2
  obtain ⟨G, hGA, hτG, hGτ⟩ := exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero hint0 h00 hdet
  have hτ0A : IsAdmissibleSubst ρ τ0 := fun m => ⟨hint0 m, by rw [h00, norm_zero]; exact hρ0⟩
  have hGA' : IsAdmissibleSubst ρ G := isAdmissibleSubst_of_le hGA hρ0
  have hRn : IsAdmissibleSubst ρ (translateSubst fun m => -a m) := isAdmissibleSubst_translateSubst hρ1.le fun m => by simpa using (hτA m).2
  set σ' : Fin j → Polydisc.PolydiscSeries j P := fun m => Polydisc.comp (translateSubst fun n => -a n) (G m) with hσ
  have hσA : IsAdmissibleSubst ρ σ' := isAdmissibleSubst_comp hRn hGA' hρ0 hρ1.le
  have hτR : ∀ n, Polydisc.comp τ (translateSubst (fun n => -a n) n) = τ0 n := fun n => by
    rw [translateSubst, comp_add hτA hρ0 hρ1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X n), comp_C, comp_X, hτ0, map_neg]; ring
  have hτrc : ∀ m, τ m = Polydisc.comp τ0 (translateSubst a m) := fun m => by
    rw [translateSubst, comp_add hτ0A hρ0 hρ1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X, hτ0]; ring
  have h1 : ∀ m, Polydisc.comp τ (σ' m) = X m := fun m => by
    rw [hσ, comp_comp hτA hRn hρ0 hρ1 (hGA m).1.hasBoundedCoeffs, funext hτR, hτG]
  have hστ0 : ∀ n, Polydisc.comp σ' (τ0 n) = translateSubst (fun n => -a n) n := fun n => by
    rw [hσ, ← comp_comp hRn hGA' hρ0 hρ1 (hint0 n).hasBoundedCoeffs, hGτ, comp_X]
  have h2 : ∀ m, Polydisc.comp σ' (τ m) = X m := fun m => by
    have hb : HasBoundedCoeffs (translateSubst a m) := show HasBoundedCoeffs (C (a m) + X m) from hasBoundedCoeffs_add (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m)
    rw [hτrc m, comp_comp hσA hτ0A hρ0 hρ1 hb, funext hστ0, translateSubst,
      comp_add hRn hρ0 hρ1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X, translateSubst, map_neg]; ring
  refine ⟨σ', isPolydiscAutomorphism_of_isAdmissibleSubst hρ1 hσA ?_, h1, h2⟩
  have hj := jacobian_comp hσA hτA hρ0 hρ1
  rw [funext h2, jacobian_X] at hj
  have hc := congrArg constantCoeff hj
  rw [map_one, map_mul] at hc
  have n1 : ‖constantCoeff (Polydisc.comp σ' (Polydisc.jacobian τ))‖ ≤ 1 :=
    norm_constantCoeff_le_one_of_hasIntegralCoeffs (isCoeffBoundedPow_exponent_zero_iff.1
      (isCoeffBoundedPow_comp hσA hρ0 hρ1.le zero_le_one (isCoeffBoundedPow_exponent_zero_iff.2 (hasIntegralCoeffs_jacobian fun m => (hτA m).1))))
  have n2 : ‖constantCoeff (Polydisc.jacobian σ')‖ ≤ 1 :=
    norm_constantCoeff_le_one_of_hasIntegralCoeffs (hasIntegralCoeffs_jacobian fun m => (hσA m).1)
  have hn := congrArg norm hc
  rw [norm_one, norm_mul] at hn
  nlinarith [norm_nonneg (constantCoeff (Polydisc.comp σ' (Polydisc.jacobian τ))),
    norm_nonneg (constantCoeff (Polydisc.jacobian σ'))]

end

end Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
