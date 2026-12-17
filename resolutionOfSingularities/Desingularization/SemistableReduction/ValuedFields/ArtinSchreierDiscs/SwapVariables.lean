import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LevelData
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma swapVariables_spec (s : Fin j ≃ Fin j) (m : Fin j) :
    IntegralityCondition (X (s m) : series j P) ∧ constantCoeff (X (s m) : series j P) = 0 := by
  refine ⟨fun I => ?_, by simp⟩
  rw [coeff_X]
  split_ifs <;> simp

lemma injective_swapVariables (a b : Fin j) :
    ComparisonInjective (fun m => (X (Equiv.swap a b m) : series j P)) := by
  refine isInjectiveSubst_of_leftInverse (fun m => (X (Equiv.swap a b m) : series j P))
    (fun m => (X (Equiv.swap a b m) : series j P))
    (swapVariables_spec (Equiv.swap a b)) (swapVariables_spec (Equiv.swap a b)) fun m => ?_
  rw [subst_X (hasSubst_of_constantCoeff _ (swapVariables_spec (Equiv.swap a b))), Equiv.swap_apply_self]

lemma exists_smul_isIntegral (onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {f : series j P} (hf : IsBounded f) :
    ∃ a : P, a ≠ 0 ∧ IntegralityCondition (a • f) := by
  obtain ⟨C, hC⟩ := hf
  have hM : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨a, ha⟩ := onto (1 / max C 1) (by positivity)
  refine ⟨a, fun h => ?_, fun I => ?_⟩
  · rw [h, norm_zero] at ha
    exact absurd ha.symm (by positivity)
  · rw [coeff_smul, norm_mul, ha, one_div, inv_mul_le_iff₀ hM, mul_one]
    exact (hC I).trans (le_max_left _ _)

end

theorem coord_valuation_eq {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    (onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {β : Fin j → series j P}
    {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} {i : Fin j} {p N : ℕ}
    (e : Fin j → series j P) (m₀ : Fin j) (he : coordinateFunction T i p N e)
    (hβ : ∀ m, m ≠ i → ∃ g : series j P, IsBounded g ∧ SupportedIn {l | l ≠ m₀} g ∧ β m = subst e g) :
    ∃ c, Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ValuationCoordinates p β T i N c := by
  set s := Equiv.swap i m₀ with hs
  set w : Fin j → series j P := fun m => X (s m) with hw
  have hwP := swapVariables_spec (P := P) s
  have hw' : HasSubst w := hasSubst_of_constantCoeff w hwP
  have he' : HasSubst e := hasSubst_of_constantCoeff e he.1.1
  have hcP := (isInjectiveSubst_comp he.1 (injective_swapVariables (P := P) i m₀)).1
  have hc' : HasSubst (fun m => subst e (w m)) := hasSubst_of_constantCoeff _ hcP
  have hcomp : ∀ g, subst (fun m => subst e (w m)) g = subst e (subst w g) := fun g => by
    rw [subst_comp_subst_apply (R := P) hw' he']
  have hsw : ∀ h, subst (fun m => subst e (w m)) (subst w h) = subst e h := fun h => by
    rw [subst_comp_subst_apply (R := P) hw' hc']
    congr 1
    funext m
    simp only [hw]
    rw [subst_X hc', subst_X he', hs, Equiv.swap_apply_self]
  have hbs : ∀ {g : series j P}, IsBounded g → IsBounded (subst w g) := fun hg => hasBoundedCoeffs_subst hwP hg
  refine ⟨fun m => subst e (w m), isInjectiveSubst_comp he.1 (injective_swapVariables i m₀), ?_, ?_⟩
  · intro f hf
    constructor
    · intro hk
      obtain ⟨a, ha0, hai⟩ := exists_smul_isIntegral onto hf
      obtain ⟨g, hg, hfg⟩ := he.2.2 _ ⟨hai, mem_ker_smul (T := T) i _ a hk⟩
      have hgb : IsBounded (a⁻¹ • g) := ⟨‖a⁻¹‖, fun I => by
        rw [coeff_smul, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hg I)⟩
      refine ⟨subst w (a⁻¹ • g), hbs hgb, ?_⟩
      rw [hsw, subst_smul he', ← hfg, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨a, ha0, hai⟩ := exists_smul_isIntegral onto (hbs hg)
      have hk := (he.2.1 _ hai).2
      rw [subst_smul he'] at hk
      have hk2 := mem_ker_smul (T := T) i _ a⁻¹ hk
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

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
