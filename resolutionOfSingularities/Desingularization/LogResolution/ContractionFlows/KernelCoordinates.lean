import Desingularization.LogResolution.ContractionFlows.IntegralCoordinates
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffNormLeOne_X_and_constantCoeff_X (s : Fin j ≃ Fin j) (m : Fin j) :
    CoeffNormLeOne (X (s m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ constantCoeff (X (s m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  refine ⟨fun I => ?_, by simp⟩
  rw [coeff_X]
  split_ifs <;> simp

lemma isCoeffwiseInjectiveSubst_X_swap (a b : Fin j) :
    IsCoeffwiseInjectiveSubst (fun m => (X (Equiv.swap a b m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  refine isCoeffwiseInjectiveSubst_of_leftInverse (fun m => (X (Equiv.swap a b m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (fun m => (X (Equiv.swap a b m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (coeffNormLeOne_X_and_constantCoeff_X (Equiv.swap a b)) (coeffNormLeOne_X_and_constantCoeff_X (Equiv.swap a b)) fun m => ?_
  rw [subst_X (hasSubst_of_coeffNormLeOne _ (coeffNormLeOne_X_and_constantCoeff_X (Equiv.swap a b))), Equiv.swap_apply_self]

lemma exists_smul_coeffNormLeOne (onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    ∃ a : P, a ≠ 0 ∧ CoeffNormLeOne (a • f) := by
  obtain ⟨C, hC⟩ := hf
  have hM : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨a, ha⟩ := onto (1 / max C 1) (by positivity)
  refine ⟨a, fun h => ?_, fun I => ?_⟩
  · rw [h, norm_zero] at ha
    exact absurd ha.symm (by positivity)
  · rw [coeff_smul, norm_mul, ha, one_div, inv_mul_le_iff₀ hM, mul_one]
    exact (hC I).trans (le_max_left _ _)

end

theorem exists_isKernelCoordinates_of_isIntegralCoordinates {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    (onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {i : Fin j} {p N : ℕ}
    (e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m₀ : Fin j) (he : IsIntegralCoordinates T i p N e)
    (hβ : ∀ m, m ≠ i → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.VarsSubset {l | l ≠ m₀} g ∧ β m = subst e g) :
    ∃ c, Desingularization.LogResolution.ArtinSchreierFlows.IsKernelCoordinates p β T i N c := by
  set s := Equiv.swap i m₀ with hs
  set w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => X (s m) with hw
  have hwP := coeffNormLeOne_X_and_constantCoeff_X (P := P) s
  have hw' : HasSubst w := hasSubst_of_coeffNormLeOne w hwP
  have he' : HasSubst e := hasSubst_of_coeffNormLeOne e he.1.1
  have hcP := (isCoeffwiseInjectiveSubst_comp he.1 (isCoeffwiseInjectiveSubst_X_swap (P := P) i m₀)).1
  have hc' : HasSubst (fun m => subst e (w m)) := hasSubst_of_coeffNormLeOne _ hcP
  have hcomp : ∀ g, subst (fun m => subst e (w m)) g = subst e (subst w g) := fun g => by
    rw [subst_comp_subst_apply (R := P) hw' he']
  have hsw : ∀ h, subst (fun m => subst e (w m)) (subst w h) = subst e h := fun h => by
    rw [subst_comp_subst_apply (R := P) hw' hc']
    congr 1
    funext m
    simp only [hw]
    rw [subst_X hc', subst_X he', hs, Equiv.swap_apply_self]
  have hbs : ∀ {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w g) := fun hg => hasBoundedCoeffs_subst hwP hg
  refine ⟨fun m => subst e (w m), isCoeffwiseInjectiveSubst_comp he.1 (isCoeffwiseInjectiveSubst_X_swap i m₀), ?_, ?_⟩
  · intro f hf
    constructor
    · intro hk
      obtain ⟨a, ha0, hai⟩ := exists_smul_coeffNormLeOne onto hf
      obtain ⟨g, hg, hfg⟩ := he.2.2 _ ⟨hai, isKilledByHasseDerivatives_smul (T := T) i _ a hk⟩
      have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a⁻¹ • g) := ⟨‖a⁻¹‖, fun I => by
        rw [coeff_smul, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hg I)⟩
      refine ⟨subst w (a⁻¹ • g), hbs hgb, ?_⟩
      rw [hsw, subst_smul he', ← hfg, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨a, ha0, hai⟩ := exists_smul_coeffNormLeOne onto (hbs hg)
      have hk := (he.2.1 _ hai).2
      rw [subst_smul he'] at hk
      have hk2 := isKilledByHasseDerivatives_smul (T := T) i _ a⁻¹ hk
      rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul, ← hcomp] at hk2
  · intro m hm
    obtain ⟨g, hg, hon, hβm⟩ := hβ m hm
    refine ⟨subst w g, hbs hg, ?_, by rw [hsw]; exact hβm⟩
    have hr : subst w g = rename s.toEmbedding g := by rw [rename_eq_subst]; rfl
    intro I hI l hl
    obtain ⟨J, hEmbDomainEq⟩ : ∃ J, Finsupp.embDomain s.toEmbedding J = I := by
      refine ⟨Finsupp.embDomain s.toEmbedding I, ?_⟩
      ext l'
      have h2 : l' = s.toEmbedding (s.toEmbedding l') := by simp [hs]
      conv_lhs => rw [h2]
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]
    rw [hr, ← hEmbDomainEq, coeff_embDomain_rename] at hI
    rw [← hEmbDomainEq, Finsupp.support_embDomain, Finset.mem_map] at hl
    obtain ⟨l0, hl0, rfl⟩ := hl
    have h0 := hon J hI l0 hl0
    simp only [Set.mem_ofPred_eq] at h0 ⊢
    intro h
    apply h0
    have := congrArg s h
    simpa [hs, Equiv.swap_apply_self] using this

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong
