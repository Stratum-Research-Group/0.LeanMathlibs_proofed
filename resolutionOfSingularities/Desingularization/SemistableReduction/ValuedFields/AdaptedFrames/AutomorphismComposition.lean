import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AdmissibleMaps
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma norm_sub_le_max_norm (x y : P) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

lemma mem_disk_sub {y z : Fin j → P} (hy : IsInDomain y) (hz : IsInDomain z) : IsInDomain fun m => y m - z m := fun m =>
  lt_of_le_of_lt (norm_sub_le_max_norm _ _) (max_lt (hy m) (hz m))

theorem lipschitz_of_hasIntegralCoeffs {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) {y z : Fin j → P} (hy : IsInDomain y) (hz : IsInDomain z) :
    ‖evalAt y f - evalAt z f‖ ≤ ‖y - z‖ := by
  have hw := mem_disk_sub hy hz
  have hfb : IsBounded f := ⟨1, hf⟩
  have h0 : IsInDomain (0 : Fin j → P) := fun m => by simp
  have e1 : evalAt y f = evalAt (fun m => y m - z m) (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter z) f) := by
    rw [evalAt_recenter hz hw hfb]; congr 1; funext m; ring
  have e2 : evalAt z f = constantCoeff (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter z) f) := by
    rw [← evalAt_zero_eq_constantCoeff, evalAt_recenter hz h0 hfb]; congr 1; funext m; simp
  rw [e1, e2]
  have hnw : ‖y - z‖ < 1 := (pi_norm_lt_iff zero_lt_one).2 fun m => by simpa using hw m
  have := norm_evalAt_sub_const_le (norm_nonneg (y - z)) hnw
    (fun m => by simpa using norm_le_pi_norm (y - z) m) zero_le_one
    (f := comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter z) f) (fun I => by
      refine (norm_coeff_le_supNorm (isBounded_recenter hz hfb) I).trans ?_
      rw [supNorm_recenter hz hfb]; exact supNorm_le zero_le_one hf)
  rwa [mul_one] at this

theorem isAutomorphism_comp {A B : Fin j → series j P} (hA : IsAutomorphism A) (hB : IsAutomorphism B) : IsAutomorphism fun m => comparison A (B m) := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isAdmissible_of_isAutomorphism hA
  obtain ⟨ρ2, h20, h21, hB'⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isAdmissible_of_isAutomorphism hB
  have hA'' := isAdmissible_mono hA' (le_max_left ρ1 ρ2)
  have hB'' := isAdmissible_mono hB' (le_max_right ρ1 ρ2)
  have hρ0 : 0 ≤ max ρ1 ρ2 := le_max_of_le_left h10
  have hρ1 : max ρ1 ρ2 < 1 := max_lt h11 h21
  refine isAutomorphism_of_isAdmissible hρ1 (isAdmissible_comp hA'' hB'' hρ0 hρ1.le) ?_
  rw [jacobian_comp hA'' hB'' hρ0 hρ1, map_mul, norm_mul,
    norm_constantCoeff_comp hA'' hρ0 hρ1 (isIntegral_jacobian fun m => (hB.1 m).1) hB.2, hA.2, one_mul]

lemma comp_pair {A B : Fin j → series j P} (hA : IsAutomorphism A) (hB : IsAutomorphism B) {f : series j P} (hf : IsBounded f) :
    comparison A (comparison B f) = comparison (fun m => comparison A (B m)) f := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isAdmissible_of_isAutomorphism hA
  obtain ⟨ρ2, h20, h21, hB'⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isAdmissible_of_isAutomorphism hB
  exact comp_comp (isAdmissible_mono hA' (le_max_left ρ1 ρ2)) (isAdmissible_mono hB' (le_max_right ρ1 ρ2))
    (le_max_of_le_left h10) (max_lt h11 h21) hf

lemma hasBoundedCoeffs_comp_automorphism {A : Fin j → series j P} (hA : IsAutomorphism A) {f : series j P} (hf : IsBounded f) : IsBounded (comparison A f) := by
  obtain ⟨ρ, h0, h1, hA'⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isAdmissible_of_isAutomorphism hA
  exact hasBoundedCoeffs_comp hA' h0 h1.le hf

lemma evalAt_comp_automorphism {A : Fin j → series j P} (hA : IsAutomorphism A) {x : Fin j → P} (hx : IsInDomain x) {f : series j P}
    (hf : IsBounded f) : evalAt x (comparison A f) = evalAt (fun m => evalAt x (A m)) f := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isAdmissible_of_isAutomorphism hA
  obtain ⟨ρ2, h20, h21, hx'⟩ := exists_radius hx
  exact evalAt_comp (isAdmissible_mono hA' (le_max_left ρ1 ρ2)) (le_max_of_le_left h10) (max_lt h11 h21)
    (fun m => (hx' m).trans (le_max_right _ _)) hf

lemma evalAt_mem_disk_of_isAutomorphism {A : Fin j → series j P} (hA : IsAutomorphism A) {x : Fin j → P} (hx : IsInDomain x) :
    IsInDomain fun m => evalAt x (A m) := by
  obtain ⟨ρ1, h10, h11, hA'⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.isAdmissible_of_isAutomorphism hA
  obtain ⟨ρ2, h20, h21, hx'⟩ := exists_radius hx
  intro m
  exact lt_of_le_of_lt (norm_evalAt_le (isAdmissible_mono hA' (le_max_left ρ1 ρ2)) (le_max_of_le_left h10)
    (max_lt h11 h21).le (fun i => (hx' i).trans (le_max_right _ _)) m) (max_lt h11 h21)

theorem supNorm_le_of_forall_norm_evalAt_le {k : Type u} [Field k] [Algebra k P] (hP : LargeAction k P) {f : series j P} (hf : IsBounded f)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, IsInDomain x → ‖evalAt x f‖ ≤ c) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f ≤ c := by
  rw [supNorm_eq_iSup_of_large hP hf]
  exact Real.iSup_le (fun x => h x.1 x.2) hc
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma valuation_coeff_lift_zero (hj : j ≤ n) (g : series j P) : coordinateValuation hj (chartLift hj g) 0 = g := by
  ext J; rw [coeff_varChange, Finsupp.mapDomain_zero, add_zero, coeff_embed_map]

lemma subst_lift {τ : Fin n → series n P} {τu : Fin j → series j P} (hj : j ≤ n) (hτ0 : ∀ m, constantCoeff (τ m) = 0)
    (hτu0 : ∀ m, constantCoeff (τu m) = 0) (hτ : ∀ m, τ (Fin.castLE hj m) = chartLift hj (τu m)) (f : series j P) :
    subst τ (chartLift hj f) = chartLift hj (subst τu f) := by
  unfold chartLift
  rw [subst_comp_subst_apply (hasSubst_embed hj) (hasSubst_of_constantCoeff_zero hτ0),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hτu0) (hasSubst_embed hj)]
  congr 1; funext m
  rw [subst_X (hasSubst_of_constantCoeff_zero hτ0), hτ m]; rfl
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator
