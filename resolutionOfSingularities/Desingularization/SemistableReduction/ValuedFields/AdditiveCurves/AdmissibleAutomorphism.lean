import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralJacobian
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

lemma _root_.Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral.isBounded {j : ℕ} {P : Type u} [NormedField P] {f : GlobalFrames.series j P}
    (h : GlobalFrames.IsIntegral f) : IsBounded f := ⟨1, h⟩

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isAdmissible_of_isAutomorphism {τ : Fin j → GlobalFrames.series j P} (hτ : GlobalFrames.IsAutomorphism τ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissible ρ τ := by
  obtain ⟨ρ, h0, h1, h⟩ := exists_radius (a := fun m => constantCoeff (τ m)) fun m => (hτ.1 m).2
  exact ⟨ρ, h0, h1, fun m => ⟨(hτ.1 m).1, h m⟩⟩

lemma isAutomorphism_of_isAdmissible {ρ : ℝ} (hρ1 : ρ < 1) {τ : Fin j → GlobalFrames.series j P} (hτ : IsAdmissible ρ τ)
    (hj : ‖constantCoeff (GlobalFrames.jacobian τ)‖ = 1) : GlobalFrames.IsAutomorphism τ :=
  ⟨fun m => ⟨(hτ m).1, (hτ m).2.trans_lt hρ1⟩, hj⟩

theorem isAutomorphism_inv {τ : Fin j → GlobalFrames.series j P} (hτ : GlobalFrames.IsAutomorphism τ) :
    ∃ σ' : Fin j → GlobalFrames.series j P, GlobalFrames.IsAutomorphism σ' ∧ (∀ m, GlobalFrames.comparison τ (σ' m) = X m) ∧
      ∀ m, GlobalFrames.comparison σ' (τ m) = X m := by
  obtain ⟨ρ, hρ0, hρ1, hτA⟩ := isAdmissible_of_isAutomorphism hτ
  set a : Fin j → P := fun m => constantCoeff (τ m) with ha
  set τ0 : Fin j → GlobalFrames.series j P := fun m => τ m - C (a m) with hτ0
  have hint0 : ∀ m, GlobalFrames.IsIntegral (τ0 m) := fun m =>
    (integralSubring j P).sub_mem (hτA m).1 (fun I => by
      rw [coeff_C]; split_ifs
      · exact (hτA m).2.trans hρ1.le
      · simp)
  have h00 : ∀ m, constantCoeff (τ0 m) = 0 := fun m => by
    simp [hτ0, ha]
  have hlin : ∀ a' b, coeff (Finsupp.single b 1) (τ0 a') = constantCoeff (pairing b (τ a')) := by
    intro a' b
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add, hτ0]
    simp [coeff_C]
  have hdet : ‖(Matrix.of fun a' b => coeff (Finsupp.single b 1) (τ0 a')).det‖ = 1 := by
    have : (Matrix.of fun a' b => coeff (Finsupp.single b 1) (τ0 a')) =
        (Matrix.of fun a' b => pairing b (τ a')).map constantCoeff := by
      ext a' b; rw [Matrix.of_apply, hlin]; rfl
    rw [this, show ((Matrix.of fun a' b => pairing b (τ a')).map constantCoeff).det =
      constantCoeff (Matrix.of fun a' b => pairing b (τ a')).det from (RingHom.map_det _ _).symm]
    exact hτ.2
  obtain ⟨G, hGA, hτG, hGτ⟩ := inv_zero hint0 h00 hdet
  have hτ0A : IsAdmissible ρ τ0 := fun m => ⟨hint0 m, by rw [h00, norm_zero]; exact hρ0⟩
  have hGA' : IsAdmissible ρ G := isAdmissible_mono hGA hρ0
  have hRn : IsAdmissible ρ (recenter fun m => -a m) := isAdmissible_recenter hρ1.le fun m => by simpa using (hτA m).2
  set σ' : Fin j → GlobalFrames.series j P := fun m => GlobalFrames.comparison (recenter fun n => -a n) (G m) with hσ
  have hσA : IsAdmissible ρ σ' := isAdmissible_comp hRn hGA' hρ0 hρ1.le
  have hτR : ∀ n, GlobalFrames.comparison τ (recenter (fun n => -a n) n) = τ0 n := fun n => by
    rw [recenter, comp_add hτA hρ0 hρ1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X n), comp_C, comp_X, hτ0, map_neg]; ring
  have hτrc : ∀ m, τ m = GlobalFrames.comparison τ0 (recenter a m) := fun m => by
    rw [recenter, comp_add hτ0A hρ0 hρ1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X, hτ0]; ring
  have h1 : ∀ m, GlobalFrames.comparison τ (σ' m) = X m := fun m => by
    rw [hσ, comp_comp hτA hRn hρ0 hρ1 (hGA m).1.isBounded, funext hτR, hτG]
  have hστ0 : ∀ n, GlobalFrames.comparison σ' (τ0 n) = recenter (fun n => -a n) n := fun n => by
    rw [hσ, ← comp_comp hRn hGA' hρ0 hρ1 (hint0 n).isBounded, hGτ, comp_X]
  have h2 : ∀ m, GlobalFrames.comparison σ' (τ m) = X m := fun m => by
    have hb : IsBounded (recenter a m) := show IsBounded (C (a m) + X m) from hasBoundedCoeffs_add (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m)
    rw [hτrc m, comp_comp hσA hτ0A hρ0 hρ1 hb, funext hστ0, recenter,
      comp_add hRn hρ0 hρ1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X, recenter, map_neg]; ring
  refine ⟨σ', isAutomorphism_of_isAdmissible hρ1 hσA ?_, h1, h2⟩
  have hj := jacobian_comp hσA hτA hρ0 hρ1
  rw [funext h2, jacobian_X] at hj
  have hc := congrArg constantCoeff hj
  rw [map_one, map_mul] at hc
  have n1 : ‖constantCoeff (GlobalFrames.comparison σ' (GlobalFrames.jacobian τ))‖ ≤ 1 :=
    norm_constantCoeff_le_of_isIntegral (mem_filtration_zero_iff.1
      (mem_filtration_comp hσA hρ0 hρ1.le zero_le_one (mem_filtration_zero_iff.2 (isIntegral_jacobian fun m => (hτA m).1))))
  have n2 : ‖constantCoeff (GlobalFrames.jacobian σ')‖ ≤ 1 :=
    norm_constantCoeff_le_of_isIntegral (isIntegral_jacobian fun m => (hσA m).1)
  have hn := congrArg norm hc
  rw [norm_one, norm_mul] at hn
  nlinarith [norm_nonneg (constantCoeff (GlobalFrames.comparison σ' (GlobalFrames.jacobian τ))),
    norm_nonneg (constantCoeff (GlobalFrames.jacobian σ'))]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
