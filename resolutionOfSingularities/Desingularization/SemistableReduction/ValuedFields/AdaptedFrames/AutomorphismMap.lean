import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MonomialSupport
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomial_map (g : P →+* P) (τ : Fin j → series j P) (I : Fin j →₀ ℕ) :
    monomialSet (fun m => map g (τ m)) I = map g (monomialSet τ I) := by
  simp [monomialSet, Finsupp.prod, map_prod, map_pow]

lemma isBounded_map (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (map g f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma isIntegral_map (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map g f) := fun I => by rw [coeff_map, hg]; exact hf I

theorem map_comp [CompleteSpace P] (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {ρ : ℝ} {τ : Fin j → series j P}
    (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) :
    map g (comparison τ f) = comparison (fun m => map g (τ m)) (map g f) := by
  have hc : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  ext J
  rw [coeff_map, coeff_comp, coeff_comp, (summable_comp hτ hρ0 hρ1 hf J).map_tsum g hc]
  congr 1
  funext I
  rw [map_mul, monomial_map, coeff_map, coeff_map]

lemma evalAt_zero (f : series j P) : evalAt (fun _ => (0 : P)) f = constantCoeff f := by
  unfold evalAt
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.2 hI
    rw [Finsupp.prod, Finset.prod_eq_zero hm (by simp [zero_pow (Finsupp.mem_support_iff.1 hm)]), mul_zero]

lemma const_comp [CompleteSpace P] {ρ : ℝ} {τ : Fin j → series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) :
    constantCoeff (comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← evalAt_zero, evalAt_comp hτ hρ0 hρ1 (fun _ => by simpa using hρ0) hf]
  simp only [evalAt_zero]

lemma norm_evalAt_unit [CompleteSpace P] {F : series j P} (hF : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral F) (h1 : ‖constantCoeff F‖ = 1)
    {a : Fin j → P} (ha : IsInDomain a) : ‖evalAt a F‖ = 1 := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius ha
  have hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded F := ⟨1, hF⟩
  have hg : filtration ρ 1 1 (F - C (constantCoeff F)) := by
    refine mem_filtration_of_support (fun J => ?_) (fun J hJ => ?_) hρ0
    · rw [map_sub, coeff_C]
      split_ifs with h
      · subst h; simp [coeff_zero_eq_constantCoeff_apply]
      · simpa using hF J
    · have : J = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
      subst this; simp [coeff_zero_eq_constantCoeff_apply]
  have he := norm_evalAt_of_mem_filtration hρ0 hρ1.le hρ zero_le_one hg
  have hsplit : evalAt a F = constantCoeff F + evalAt a (F - C (constantCoeff F)) := by
    rw [eval_sub ha hb (hasBoundedCoeffs_C _), eval_C]; ring
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; linarith), h1]
  exact max_eq_left (by linarith)

theorem isAutomorphism_comp [CompleteSpace P] {τ σ' : Fin j → series j P} (hτ : IsAutomorphism τ) (hσ : IsAutomorphism σ') :
    IsAutomorphism (fun m => comparison τ (σ' m)) := by
  obtain ⟨ρ1, h10, h11, ha1⟩ := isAdmissible_of_isAutomorphism hτ
  obtain ⟨ρ2, h20, h21, ha2⟩ := isAdmissible_of_isAutomorphism hσ
  set ρ := max ρ1 ρ2
  have hρ0 : 0 ≤ ρ := le_max_of_le_left h10
  have hρ1 : ρ < 1 := max_lt h11 h21
  have ha1' := isAdmissible_mono ha1 (le_max_left ρ1 ρ2)
  have ha2' := isAdmissible_mono ha2 (le_max_right ρ1 ρ2)
  have hc := isAdmissible_comp ha1' ha2' hρ0 hρ1.le
  refine isAutomorphism_of_isAdmissible hρ1 hc ?_
  rw [jacobian_comp ha1' ha2' hρ0 hρ1, map_mul, const_comp ha1' hρ0 hρ1 (isIntegral_jacobian fun m => (ha2' m).1).isBounded,
    norm_mul, hτ.2, mul_one]
  exact norm_evalAt_unit (isIntegral_jacobian fun m => (ha2' m).1) hσ.2 fun m => (hτ.1 m).2

lemma isAutomorphism_map (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {τ : Fin j → series j P} (hτ : IsAutomorphism τ) :
    IsAutomorphism (fun m => map g (τ m)) := by
  refine ⟨fun m => ⟨isIntegral_map g hg (hτ.1 m).1, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hg]
    exact (hτ.1 m).2
  · have : jacobian (fun m => map g (τ m)) = map g (jacobian τ) := by
      simp only [jacobian, RingHom.map_det]
      congr 1; ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, coeff_map, map_mul, map_natCast]
    rw [this, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hg]
    exact hτ.2

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
