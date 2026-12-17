import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RecenterRescale
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma rescale_comp_sub {ρ : ℝ} {τ : Fin j → series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {f g : series j P} (hf : IsBounded f) (hg : IsBounded g) : comparison τ (f - g) = comparison τ f - comparison τ g := by
  have key : ∀ a : bounded (Fin j) P, comparison τ (a : series j P) = comparisonHom hτ hρ0 hρ1 a := fun _ => rfl
  have eF : f = ((⟨f, hf⟩ : bounded (Fin j) P) : series j P) := rfl
  have eG : g = ((⟨g, hg⟩ : bounded (Fin j) P) : series j P) := rfl
  rw [eF, eG, ← Subalgebra.coe_sub, key, key, key, map_sub]

lemma rescale_comp_recenter {ρ : ℝ} {τ : Fin j → series j P} (hτ : IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (y : Fin j → P) (m : Fin j) : comparison τ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y m) = C (y m) + τ m := by
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _), comp_C, comp_X]

lemma rescale_admissible_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) {G : Fin j → series j P}
    (hG : ∀ m, IntegralityCondition (G m) ∧ constantCoeff (G m) = 0) : IsAdmissible ρ G :=
  fun m => ⟨(hG m).1, by rw [(hG m).2, norm_zero]; exact hρ0⟩

theorem recenter_subst {x : Fin j → P} (hx : IsInDomain x) {G : Fin j → series j P}
    (hG : ∀ m, IntegralityCondition (G m) ∧ constantCoeff (G m) = 0) {F : series j P} (hF : IntegralityCondition F) :
    recenter x (subst G F) = subst (fun m => recenter x (G m)) (recenter (fun m => evalAt x (G m)) F) ∧
      evalAt x (subst G F) = evalAt (fun m => evalAt x (G m)) F := by
  set y : Fin j → P := fun m => evalAt x (G m) with hy
  have hyD : IsInDomain y := fun m => rescale_norm_evalAt_lt hx (hG m).1 (hG m).2
  obtain ⟨ρ, h0, h1, hrx, hry⟩ := exists_radius_of_large hx hyD
  have hAx : IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) := isAdmissible_recenter h1.le hrx
  have hAy : IsAdmissible ρ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y) := isAdmissible_recenter h1.le hry
  have hAG : IsAdmissible ρ G := rescale_admissible_zero h0 hG
  set τ' : Fin j → series j P := fun m => recenter x (G m) with hτ'
  have hτ'i : ∀ m, IntegralityCondition (τ' m) ∧ constantCoeff (τ' m) = 0 := fun m =>
    ⟨(recenter_isIntegral hx (hG m).1).1, (recenter_isIntegral hx (hG m).1).2.1⟩
  have hAτ : IsAdmissible ρ τ' := rescale_admissible_zero h0 hτ'i
  have hFb : IsBounded F := rescale_isIntegral_bounded hF
  have hsub : subst G F = comparison G F := (comp_eq_subst (fun m => (hG m).2) F).symm
  have hev : evalAt x (subst G F) = evalAt y F := by
    rw [hsub, evalAt_comp hAG h0 h1 hrx hFb]
  refine ⟨?_, hev⟩
  have h2 : (fun m => comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (G m)) = fun m => comparison τ' (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y m) := by
    funext m
    rw [rescale_comp_recenter hAτ h0 h1]; simp only [hτ', recenter, hy]; ring
  have hryb : IsBounded (comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter y) F) := hasBoundedCoeffs_comp hAy h0 h1.le hFb
  rw [← comp_eq_subst (fun m => (hτ'i m).2), recenter, recenter, rescale_comp_sub hAτ h0 h1 hryb (hasBoundedCoeffs_C _), comp_C,
    hev, hsub, comp_comp hAx hAG h0 h1 hFb, h2, ← comp_comp hAτ hAy h0 h1 hFb]

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
