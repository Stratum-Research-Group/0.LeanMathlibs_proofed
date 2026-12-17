import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AutomorphismComposition
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
universe u

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator.Conjugation
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def conjugate (σ τu δ : Fin j → series j P) : Fin j → series j P :=
  fun m => comparison (fun i => comparison σ (δ i)) (τu m)

lemma hasBoundedCoeffs_of_isAutomorphism {A : Fin j → series j P} (hA : IsAutomorphism A) (m : Fin j) : IsBounded (A m) := ⟨1, (hA.1 m).1⟩

variable {σ τu δ : Fin j → series j P}

lemma isAutomorphism_conjugate (hσ : IsAutomorphism σ) (hτ : IsAutomorphism τu) (hδ : IsAutomorphism δ) : IsAutomorphism (conjugate σ τu δ) :=
  isAutomorphism_comp (isAutomorphism_comp hσ hδ) hτ

lemma cancel_conj (hσ : IsAutomorphism σ) (hτ : IsAutomorphism τu) (h2 : ∀ m, comparison σ (τu m) = X m) {g : series j P} (hg : IsBounded g) :
    comparison σ (comparison τu g) = g := by
  rw [comp_pair hσ hτ hg]
  simp_rw [h2]
  exact comp_X_eq_self g

lemma comp_conjugate (hσ : IsAutomorphism σ) (hτ : IsAutomorphism τu) (h1 : ∀ m, comparison τu (σ m) = X m) (hδ : IsAutomorphism δ) (m : Fin j) :
    comparison τu (conjugate σ τu δ m) = comparison δ (τu m) := by
  unfold conjugate
  rw [comp_pair hτ (isAutomorphism_comp hσ hδ) (hasBoundedCoeffs_of_isAutomorphism hτ m)]
  have e : (fun i => comparison τu (comparison σ (δ i))) = δ := funext fun i => by
    rw [comp_pair hτ hσ (hasBoundedCoeffs_of_isAutomorphism hδ i)]
    simp_rw [h1]
    exact comp_X_eq_self _
  rw [e]

lemma exists_conjugate_of_isDeck (hσ : IsAutomorphism σ) (hτ : IsAutomorphism τu) (h1 : ∀ m, comparison τu (σ m) = X m) (hδ : IsAutomorphism δ) {g : series j P}
    (hg : IsBounded g) : comparison τu (comparison (conjugate σ τu δ) g) = comparison δ (comparison τu g) := by
  rw [comp_pair hτ (isAutomorphism_conjugate hσ hτ hδ) hg, comp_pair hδ hτ hg]
  congr 1
  funext m
  exact comp_conjugate hσ hτ h1 hδ m

lemma conjugate_comp (hσ : IsAutomorphism σ) (hτ : IsAutomorphism τu) (h1 : ∀ m, comparison τu (σ m) = X m) (hδ : IsAutomorphism δ) (i : Fin j) :
    comparison (conjugate σ τu δ) (σ i) = comparison σ (δ i) := by
  unfold conjugate
  rw [← comp_pair (isAutomorphism_comp hσ hδ) hτ (hasBoundedCoeffs_of_isAutomorphism hσ i), h1, comp_X]

lemma difference_eq (hσ : IsAutomorphism σ) (hτ : IsAutomorphism τu) (h1 : ∀ m, comparison τu (σ m) = X m) (hδ : IsAutomorphism δ) (i : Fin j) :
    δ i = comparison τu (comparison (conjugate σ τu δ) (σ i)) := by
  rw [conjugate_comp hσ hτ h1 hδ, comp_pair hτ hσ (hasBoundedCoeffs_of_isAutomorphism hδ i)]
  simp_rw [h1]
  exact (comp_X_eq_self _).symm

lemma weightedSupNorm_nonneg (δ : Fin j → series j P) : 0 ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ := Real.iSup_nonneg fun _ => supNorm_nonneg _

lemma supNorm_le_weightedSupNorm {δ : Fin j → series j P} (i : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ i - X i) ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ := by
  unfold Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm
  exact le_ciSup (f := fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m)) (Set.finite_range _).bddAbove i

theorem weightedSupNorm_conjugate_le {k : Type u} [Field k] [Algebra k P] (hP : LargeAction k P) (hσ : IsAutomorphism σ) (hτ : IsAutomorphism τu)
    (h2 : ∀ m, comparison σ (τu m) = X m) (hδ : IsAutomorphism δ) : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm (conjugate σ τu δ) ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ := by
  have hA := isAutomorphism_conjugate hσ hτ hδ
  refine Real.iSup_le (fun m => ?_) (weightedSupNorm_nonneg δ)
  have hX : IsBounded (X m : series j P) := ⟨1, hasIntegralCoeffs_X m⟩
  refine supNorm_le_of_forall_norm_evalAt_le hP (hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isAutomorphism hA m) hX) (weightedSupNorm_nonneg δ) fun x hx => ?_
  set z : Fin j → P := fun l => evalAt x (σ l) with hz
  have hzD : IsInDomain z := evalAt_mem_disk_of_isAutomorphism hσ hx
  set y : Fin j → P := fun i => evalAt z (δ i) with hy
  have hyD : IsInDomain y := evalAt_mem_disk_of_isAutomorphism hδ hzD
  have e1 : evalAt x (conjugate σ τu δ m) = evalAt y (τu m) := by
    unfold conjugate
    rw [evalAt_comp_automorphism (isAutomorphism_comp hσ hδ) hx (hasBoundedCoeffs_of_isAutomorphism hτ m)]
    congr 1
    funext i
    exact evalAt_comp_automorphism hσ hx (hasBoundedCoeffs_of_isAutomorphism hδ i)
  have e2 : x m = evalAt z (τu m) := by
    rw [← evalAt_comp_automorphism hσ hx (hasBoundedCoeffs_of_isAutomorphism hτ m), h2, eval_X]
  rw [eval_sub hx (hasBoundedCoeffs_of_isAutomorphism hA m) hX, eval_X, e1, e2]
  refine (lipschitz_of_hasIntegralCoeffs (hτ.1 m).1 hyD hzD).trans ?_
  refine (pi_norm_le_iff_of_nonneg (weightedSupNorm_nonneg δ)).2 fun i => ?_
  have e3 : (y - z) i = evalAt z (δ i - X i) := by
    rw [eval_sub hzD (hasBoundedCoeffs_of_isAutomorphism hδ i) ⟨1, hasIntegralCoeffs_X i⟩, eval_X]
    rfl
  rw [e3]
  exact (norm_eval_le (fun l => (hzD l).le) _ (hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isAutomorphism hδ i) ⟨1, hasIntegralCoeffs_X i⟩)).trans
    (supNorm_le_weightedSupNorm i)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CompositionOperator.Conjugation
