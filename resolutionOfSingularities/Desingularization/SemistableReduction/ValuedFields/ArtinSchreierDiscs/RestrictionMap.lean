import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.UnitRescaleCurve
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma continuous_restriction {g : P →+* P} (hg : iso g) : Continuous g :=
  AddMonoidHomClass.continuous_of_bound g 1 (fun x => by rw [hg x, one_mul])

lemma restriction_map_strictMono (g : P →+* P) (τ : Fin j → series j P) (I : Fin j →₀ ℕ) :
    map g (monomialSet τ I) = monomialSet (fun m => map g (τ m)) I := by
  simp only [monomialSet]; rw [map_finsuppProd]; simp only [map_pow]

lemma restriction_map_monotone (g : P →+* P) (a : Fin j → P) (I : Fin j →₀ ℕ) :
    g (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => g (a m)) I := by
  simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial]; rw [map_finsuppProd]; simp only [map_pow]

lemma restriction_comp_map {g : P →+* P} (hg : iso g) {ρ : ℝ} {τ : Fin j → series j P} (hA : IsAdmissible ρ τ)
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) {F : series j P} (hF : IsBounded F) :
    map g (comparison τ F) = comparison (fun m => map g (τ m)) (map g F) := by
  ext J
  rw [coeff_map, coeff_comp, coeff_comp, (summable_comp hA h0 h1 hF J).map_tsum g (continuous_restriction hg)]
  congr 1; ext I
  rw [map_mul, ← restriction_map_strictMono, coeff_map, coeff_map]

lemma eval_restriction_map {g : P →+* P} (hg : iso g) {x : Fin j → P} (hx : IsInDomain x) {F : series j P}
    (hF : IsBounded F) : g (evalAt x F) = evalAt (fun m => g (x m)) (map g F) := by
  rw [eval_eq_tsum, eval_eq_tsum, (summable_eval hx hF).map_tsum g (continuous_restriction hg)]
  congr 1; ext I; rw [map_mul, restriction_map_monotone, coeff_map]

lemma restriction_map_center (g : P →+* P) (x : Fin j → P) (m : Fin j) :
    map g (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x m) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter (fun m => g (x m)) m := by
  simp only [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, map_add, map_C, map_X]

theorem recenter_map {g : P →+* P} (hg : iso g) {x : Fin j → P} (hx : IsInDomain x) {F : series j P}
    (hF : IntegralityCondition F) : map g (recenter x F) = recenter (fun m => g (x m)) (map g F) ∧
      g (evalAt x F) = evalAt (fun m => g (x m)) (map g F) := by
  have hFb : IsBounded F := rescale_isIntegral_bounded hF
  have hev := eval_restriction_map hg hx hFb
  refine ⟨?_, hev⟩
  obtain ⟨ρ, h0, h1, hA, -⟩ := rescale_admissible hx
  rw [recenter, recenter, map_sub, map_C, restriction_comp_map hg hA h0 h1 hFb, hev]
  congr 2
  funext m; exact restriction_map_center g x m

theorem recenter_comp {x : Fin j → P} (hx : IsInDomain x) {τ : Fin j → series j P} (hτ : IsAutomorphism τ) {F : series j P}
    (hF : IntegralityCondition F) :
    recenter x (comparison τ F) = subst (fun m => recenter x (τ m)) (recenter (fun m => evalAt x (τ m)) F) ∧
      evalAt x (comparison τ F) = evalAt (fun m => evalAt x (τ m)) F := by
  obtain ⟨ρ₁, h01, h11, hA1⟩ := isAdmissible_of_isAutomorphism hτ
  obtain ⟨ρ₂, -, h12, hx2⟩ := exists_radius hx
  have h0 : 0 ≤ max ρ₁ ρ₂ := le_max_of_le_left h01
  have h1 : max ρ₁ ρ₂ < 1 := max_lt h11 h12
  have hAτ : IsAdmissible (max ρ₁ ρ₂) τ := isAdmissible_mono hA1 (le_max_left _ _)
  have hxρ : ∀ m, ‖x m‖ ≤ max ρ₁ ρ₂ := fun m => (hx2 m).trans (le_max_right _ _)
  set ρ := max ρ₁ ρ₂ with hρ
  set y : Fin j → P := fun m => evalAt x (τ m) with hy
  have hyρ : ∀ m, ‖y m‖ ≤ ρ := fun m => norm_evalAt_le hAτ h0 h1.le hxρ m
  have hAx : IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) := isAdmissible_recenter h1.le hxρ
  have hAy : IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y) := isAdmissible_recenter h1.le hyρ
  have hτI : ∀ m, IntegralityCondition (τ m) := fun m => (hτ.1 m).1
  set τ' : Fin j → series j P := fun m => recenter x (τ m) with hτ'
  have hτ'i : ∀ m, IntegralityCondition (τ' m) ∧ constantCoeff (τ' m) = 0 := fun m =>
    ⟨(recenter_isIntegral hx (hτI m)).1, (recenter_isIntegral hx (hτI m)).2.1⟩
  have hAτ' : IsAdmissible ρ τ' := rescale_admissible_zero h0 hτ'i
  have hFb : IsBounded F := rescale_isIntegral_bounded hF
  have hev : evalAt x (comparison τ F) = evalAt y F := evalAt_comp hAτ h0 h1 hxρ hFb
  refine ⟨?_, hev⟩
  have h2 : (fun m => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (τ m)) = fun m => comparison τ' (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y m) := by
    funext m
    rw [rescale_comp_recenter hAτ' h0 h1]; simp only [hτ', recenter, hy]; ring
  have hryb : IsBounded (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y) F) := hasBoundedCoeffs_comp hAy h0 h1.le hFb
  rw [← comp_eq_subst (fun m => (hτ'i m).2), recenter, recenter, rescale_comp_sub hAτ' h0 h1 hryb (hasBoundedCoeffs_C _), comp_C,
    hev, comp_comp hAx hAτ h0 h1 hFb, h2, ← comp_comp hAτ' hAy h0 h1 hFb]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
