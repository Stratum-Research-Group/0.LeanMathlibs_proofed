import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FiberSeries
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma isAdmissible_pair {τ σ' : Fin j → series j P} (hτ : IsAutomorphism τ) (hσ : IsAutomorphism σ') :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ SeriesComposition.IsAdmissible ρ τ ∧ SeriesComposition.IsAdmissible ρ σ' := by
  obtain ⟨ρ1, h01, h11, h1⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hτ
  obtain ⟨ρ2, h02, h12, h2⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hσ
  refine ⟨max ρ1 ρ2, le_max_of_le_left h01, max_lt h11 h12, ?_, ?_⟩
  · exact SeriesComposition.isAdmissible_mono h1 (le_max_left _ _)
  · exact SeriesComposition.isAdmissible_mono h2 (le_max_right _ _)

lemma isAdmissible_point {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {x : Fin j → P} (hx : IsInDomain x) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ SeriesComposition.IsAdmissible ρ τ ∧ ∀ m, ‖x m‖ ≤ ρ := by
  obtain ⟨ρ1, h01, h11, h1⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hτ
  obtain ⟨ρ2, h02, h12, h2⟩ := SeriesComposition.exists_radius hx
  refine ⟨max ρ1 ρ2, le_max_of_le_left h01, max_lt h11 h12, ?_, ?_⟩
  · exact SeriesComposition.isAdmissible_mono h1 (le_max_left _ _)
  · exact fun m => (h2 m).trans (le_max_right _ _)

lemma hasBoundedCoeffs_comp {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {f : series j P} (hf : IsBounded f) :
    IsBounded (comparison τ f) := by
  obtain ⟨ρ, h0, h1, h⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hτ
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_comp h h0 h1.le hf

lemma supNorm_comp_le {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {f : series j P} (hf : IsBounded f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (comparison τ f) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  obtain ⟨ρ, h0, h1, h⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hτ
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_comp_le h h0 h1.le hf

lemma comp_add {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {f g : series j P} (hf : IsBounded f)
    (hg : IsBounded g) : comparison τ (f + g) = comparison τ f + comparison τ g := by
  obtain ⟨ρ, h0, h1, h⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hτ
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_add h h0 h1 hf hg

lemma comp_mul {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {f g : series j P} (hf : IsBounded f)
    (hg : IsBounded g) : comparison τ (f * g) = comparison τ f * comparison τ g := by
  obtain ⟨ρ, h0, h1, h⟩ := SeriesComposition.isAdmissible_of_isAutomorphism hτ
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_mul h h0 h1 hf hg

lemma comp_sub {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {f g : series j P} (hf : IsBounded f)
    (hg : IsBounded g) : comparison τ (f - g) = comparison τ f - comparison τ g := by
  have e := comp_add hτ (SeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at e
  rw [e]
  ring

lemma comp_sum {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {ι : Type*} (s : Finset ι)
    (f : ι → series j P) (hf : ∀ i, IsBounded (f i)) :
    comparison τ (∑ i ∈ s, f i) = ∑ i ∈ s, comparison τ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SeriesComposition.comp_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      comp_add hτ (hf i) (SeriesComposition.hasBoundedCoeffs_sum s f fun i _ => hf i), ih]

lemma comp_comp {τ σ' : Fin j → series j P} (hτ : IsAutomorphism τ) (hσ : IsAutomorphism σ') {f : series j P}
    (hf : IsBounded f) : comparison τ (comparison σ' f) = comparison (fun m => comparison τ (σ' m)) f := by
  obtain ⟨ρ, h0, h1, h, h'⟩ := isAdmissible_pair hτ hσ
  exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.comp_comp h h' h0 h1 hf

lemma eval_comp {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {x : Fin j → P} (hx : IsInDomain x)
    {f : series j P} (hf : IsBounded f) :
    evalAt x (comparison τ f) = evalAt (fun m => evalAt x (τ m)) f := by
  obtain ⟨ρ, h0, h1, h, hr⟩ := isAdmissible_point hτ hx
  exact SeriesComposition.evalAt_comp h h0 h1 hr hf

lemma mem_domain_eval {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {x : Fin j → P} (hx : IsInDomain x) :
    IsInDomain fun m => evalAt x (τ m) := by
  obtain ⟨ρ, h0, h1, h, hr⟩ := isAdmissible_point hτ hx
  exact fun m => (SeriesComposition.norm_evalAt_le h h0 h1.le hr m).trans_lt h1

lemma eval_zero_point (g : series j P) : evalAt (0 : Fin j → P) g = constantCoeff g := by
  rw [SeriesComposition.eval_eq_tsum, tsum_eq_single 0]
  · simp [SeriesComposition.monomial_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hI (Finsupp.ext hc)
    simp only [SeriesComposition.monomial, Finsupp.prod, Pi.zero_apply]
    rw [Finset.prod_eq_zero (i := m) (Finsupp.mem_support_iff.2 hm) (by simp [zero_pow hm]),
      mul_zero]

lemma norm_eval_constantNorm {g : series j P} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant g) {y : Fin j → P} (hy : IsInDomain y) :
    ‖evalAt y g‖ = ‖constantCoeff g‖ := by
  classical
  obtain ⟨ρ, h0, h1, hr⟩ := SeriesComposition.exists_radius hy
  have hb : IsBounded g := ⟨_, hg.2⟩
  have hc0 : 0 < ‖constantCoeff g‖ := norm_pos_iff.2 hg.1
  have hsplit : evalAt y g = constantCoeff g + evalAt y (g - C (constantCoeff g)) := by
    rw [SeriesComposition.eval_sub hy hb (SeriesComposition.hasBoundedCoeffs_C _), SeriesComposition.eval_C]
    ring
  have htail : ‖evalAt y (g - C (constantCoeff g))‖ ≤ ‖constantCoeff g‖ * ρ := by
    apply SeriesComposition.norm_tsum_le_of_le (mul_nonneg hc0.le h0)
    intro I
    by_cases hI : I = 0
    · subst hI
      simpa using mul_nonneg hc0.le h0
    · rw [norm_mul]
      have hdeg : 1 ≤ I.degree := by
        rw [Nat.one_le_iff_ne_zero]
        intro hd
        exact hI ((Finsupp.degree_eq_zero_iff I).1 hd)
      have hm := SeriesComposition.norm_monomial_le h0 hr I
      have hcI : ‖coeff I (g - C (constantCoeff g))‖ ≤ ‖constantCoeff g‖ := by
        rw [map_sub, coeff_C, if_neg hI, sub_zero]
        exact hg.2 I
      calc ‖coeff I (g - C (constantCoeff g))‖ * ‖SeriesComposition.monomial y I‖
          ≤ ‖constantCoeff g‖ * ρ ^ I.degree :=
            mul_le_mul hcI hm (norm_nonneg _) hc0.le
        _ ≤ ‖constantCoeff g‖ * ρ :=
            mul_le_mul_of_nonneg_left (pow_le_of_le_one h0 h1.le (by omega)) hc0.le
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
  · exact max_eq_left (htail.trans (mul_le_of_le_one_right hc0.le h1.le))
  · intro he
    rw [he] at htail
    nlinarith [norm_nonneg (evalAt y (g - C (constantCoeff g)))]

lemma constantNorm_of_isAutomorphism {σ' : Fin j → series j P} (hσ : IsAutomorphism σ') : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian σ') := by
  refine ⟨fun h0 => ?_, fun I => ?_⟩
  · have h2 := hσ.2
    rw [h0, norm_zero] at h2
    exact zero_ne_one h2
  · rw [hσ.2]
    exact SeriesComposition.isIntegral_jacobian (fun m => (hσ.1 m).1) I

lemma isAutomorphism_comp {τ σ' : Fin j → series j P} (hτ : IsAutomorphism τ) (hσ : IsAutomorphism σ') :
    IsAutomorphism fun m => comparison τ (σ' m) := by
  obtain ⟨ρ, h0, h1, h, h'⟩ := isAdmissible_pair hτ hσ
  refine SeriesComposition.isAutomorphism_of_isAdmissible h1 (SeriesComposition.isAdmissible_comp h h' h0 h1.le) ?_
  rw [SeriesComposition.jacobian_comp h h' h0 h1, map_mul, norm_mul, hτ.2, mul_one]
  have e := eval_comp hτ (x := 0) (fun m => by simp)
    (SeriesComposition.isIntegral_jacobian (fun m => (hσ.1 m).1)).isBounded
  rw [eval_zero_point] at e
  rw [e, norm_eval_constantNorm (constantNorm_of_isAutomorphism hσ) (mem_domain_eval hτ (fun m => by simp)), hσ.2]

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
