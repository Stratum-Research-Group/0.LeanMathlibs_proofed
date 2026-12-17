import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RootCharts
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

noncomputable def valuation (S₀ : P) (g : PowerSeries P) : P := PowerSeries.constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ g)

noncomputable def rescale (S₀ : P) (g : PowerSeries P) : PowerSeries P :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter S₀ g - PowerSeries.C (valuation S₀ g)

noncomputable def recenter (x : Fin j → P) (F : series j P) : series j P :=
  comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) F - C (evalAt x F)

lemma rescale_monomial_zero {I : Fin j →₀ ℕ} (hI : I ≠ 0) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : Fin j → P) I = 0 := by
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.1 hI
  have hm' : m ∈ I.support := by simpa using hm
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
  exact Finset.prod_eq_zero hm' (by simp [zero_pow (Finsupp.mem_support_iff.1 hm')])

lemma rescale_evalAt_zero (F : series j P) : evalAt (0 : Fin j → P) F = constantCoeff F := by
  rw [eval_eq_tsum, tsum_eq_single 0 (fun I hI => by rw [rescale_monomial_zero hI, mul_zero])]
  simp [monomial_zero]

lemma rescale_admissible {x : Fin j → P} (hx : IsInDomain x) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) ∧ ∀ m, ‖x m‖ ≤ ρ := by
  obtain ⟨ρ, h0, h1, h⟩ := exists_radius hx
  exact ⟨ρ, h0, h1, isAdmissible_recenter h1.le h, h⟩

lemma rescale_constantCoeff_comp {ρ : ℝ} {τ : Fin j → series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f : series j P} (hf : IsBounded f) : constantCoeff (comparison τ f) = evalAt (fun m => constantCoeff (τ m)) f := by
  rw [← rescale_evalAt_zero, evalAt_comp hτ hρ0 hρ1 (fun m => by simpa using hρ0) hf]
  simp only [rescale_evalAt_zero]

lemma rescale_constantCoeff_recenter (x : Fin j → P) (m : Fin j) : constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x m) = x m := by
  simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]

lemma rescale_isIntegral_bounded {f : series j P} (hf : IntegralityCondition f) : IsBounded f := ⟨1, hf⟩

lemma rescale_supNorm_le {f : series j P} (hf : IntegralityCondition f) : supNorm f ≤ 1 := supNorm_le zero_le_one hf

lemma rescale_constantCoeff_comp_recenter {x : Fin j → P} (hx : IsInDomain x) {f : series j P} (hf : IsBounded f) :
    constantCoeff (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) f) = evalAt x f := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := rescale_admissible hx
  rw [rescale_constantCoeff_comp hA h0 h1 hf]; simp only [rescale_constantCoeff_recenter]

lemma rescale_isIntegral_comp {x : Fin j → P} (hx : IsInDomain x) {f : series j P} (hf : IntegralityCondition f) : IntegralityCondition (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) f) := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := rescale_admissible hx
  intro I
  exact (norm_coeff_le_supNorm (hasBoundedCoeffs_comp hA h0 h1.le (rescale_isIntegral_bounded hf)) I).trans
    ((supNorm_comp_le hA h0 h1.le (rescale_isIntegral_bounded hf)).trans (rescale_supNorm_le hf))

lemma rescale_isIntegral_sub_C {f : series j P} (hf : IntegralityCondition f) {c : P} (hc : ‖c‖ ≤ 1) : IntegralityCondition (f - C c) := by
  classical
  intro I
  rw [map_sub, coeff_C, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) ?_)
  rw [norm_neg]; split_ifs <;> simp [hc]

lemma rescale_norm_evalAt_le {x : Fin j → P} (hx : IsInDomain x) {f : series j P} (hf : IntegralityCondition f) : ‖evalAt x f‖ ≤ 1 :=
  (norm_eval_le (fun m => (hx m).le) f (rescale_isIntegral_bounded hf)).trans (rescale_supNorm_le hf)

lemma rescale_norm_evalAt_lt {x : Fin j → P} (hx : IsInDomain x) {f : series j P} (hf : IntegralityCondition f)
    (h0 : constantCoeff f = 0) : ‖evalAt x f‖ < 1 := by
  obtain ⟨ρ, h0', h1, -, hr⟩ := rescale_admissible hx
  have hfil : filtration ρ 1 1 f := fun J => by
    by_cases hJ : J = 0
    · subst hJ; simp [h0, h0']
    · have : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
        omega
      rw [this, pow_zero, one_mul]; exact hf J
  exact (norm_evalAt_of_mem_filtration h0' h1.le hr zero_le_one hfil).trans_lt (by simpa using h1)

theorem recenter_isIntegral {x : Fin j → P} (hx : IsInDomain x) {F : series j P} (hF : IntegralityCondition F) :
    IntegralityCondition (recenter x F) ∧ constantCoeff (recenter x F) = 0 ∧ ‖evalAt x F‖ ≤ 1 ∧
      (constantCoeff F = 0 → ‖evalAt x F‖ < 1) := by
  refine ⟨rescale_isIntegral_sub_C (rescale_isIntegral_comp hx hF) (rescale_norm_evalAt_le hx hF), ?_, rescale_norm_evalAt_le hx hF,
    rescale_norm_evalAt_lt hx hF⟩
  rw [recenter, map_sub, rescale_constantCoeff_comp_recenter hx (rescale_isIntegral_bounded hF), constantCoeff_C, sub_self]

theorem recenter_X {x : Fin j → P} (_hx : IsInDomain x) (m : Fin j) : recenter x (X m) = X m ∧ evalAt x (X m) = x m := by
  refine ⟨?_, eval_X x m⟩
  rw [recenter, comp_X, eval_X, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]; ring

theorem recenter_zero (F : series j P) : recenter 0 F = F - C (constantCoeff F) := by
  have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter (0 : Fin j → P) = fun m => X m := by funext m; simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]
  rw [recenter, this, comp_X_eq_self, rescale_evalAt_zero]

theorem recenter_ringHom {x : Fin j → P} (hx : IsInDomain x) {f g : series j P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) (c : P) (n : ℕ) :
    comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (f * g) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) f * comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) g ∧
    comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (f + g) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) f + comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) g ∧
    comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (f - g) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) f - comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) g ∧
    comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (f ^ n) = comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) f ^ n ∧ comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (C c) = C c := by
  obtain ⟨ρ, h0, h1, hA, -⟩ := rescale_admissible hx
  set H := comparisonHom hA h0 h1
  have key : ∀ a : bounded (Fin j) P, comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (a : series j P) = H a := fun _ => rfl
  set F : bounded (Fin j) P := ⟨f, rescale_isIntegral_bounded hf⟩
  set G : bounded (Fin j) P := ⟨g, rescale_isIntegral_bounded hg⟩
  have eF : f = (F : series j P) := rfl
  have eG : g = (G : series j P) := rfl
  refine ⟨?_, ?_, ?_, ?_, comp_C _ c⟩
  · rw [eF, eG, ← Subalgebra.coe_mul, key, key, key, map_mul]
  · rw [eF, eG, ← Subalgebra.coe_add, key, key, key, map_add]
  · rw [eF, eG, ← Subalgebra.coe_sub, key, key, key, map_sub]
  · rw [eF, ← SubmonoidClass.coe_pow, key, key, map_pow]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
