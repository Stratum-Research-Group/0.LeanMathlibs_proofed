import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.PolydiscAutomorphismNorm
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {j : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

noncomputable def boundaryAtZero (β : Fin j → series j F) (m : Fin j) : series j F := β m - C (constantCoeff (β m))

noncomputable def baseChange (β : Fin j → series j F) (c : Fin j → F) (m : Fin j) : series j F :=
  comparison (recenter c) (β m) - C (constantCoeff (β m))

lemma unitIntegral_recenter {c : Fin j → F} (hc : IsInDomain c) : unitIntervalSet (recenter c) := fun m =>
  ⟨fun I => by
    rw [recenter, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [coeff_C]; split_ifs <;> simp [(hc m).le]
    · rw [coeff_X]; split_ifs <;> simp,
   by simp [recenter, hc m]⟩

lemma constantCoeff_dilate (β : Fin j → series j F) (m : Fin j) : constantCoeff (boundaryAtZero β m) = 0 := by
  simp [boundaryAtZero]

lemma constantCoeff_baseChange {β : Fin j → series j F} (hβ : ∀ m, IsBounded (β m)) {c : Fin j → F} (hc : IsInDomain c)
    (hfib : ∀ m, evalAt c (β m) = constantCoeff (β m)) (m : Fin j) :
    constantCoeff (baseChange β c m) = 0 := by
  rw [baseChange, map_sub, constantCoeff_comp (unitIntegral_recenter hc) (hβ m), constantCoeff_C]
  have : (fun l => constantCoeff (recenter c l)) = c := by funext l; simp [recenter]
  rw [this, hfib, sub_self]

noncomputable def derivativeAtZero (δ : Fin j → series j F) (m : Fin j) : series j F := δ m - C (constantCoeff (δ m))

lemma constantCoeff_translate (δ : Fin j → series j F) (m : Fin j) : constantCoeff (derivativeAtZero δ m) = 0 := by
  simp [derivativeAtZero]

lemma admissible_translate {δ : Fin j → series j F} (hδ : unitIntervalSet δ) : IsAdmissible 0 (derivativeAtZero δ) := fun m =>
  ⟨fun I => by
    rw [derivativeAtZero, map_sub, coeff_C]
    split_ifs with h
    · subst h; simp [coeff_zero_eq_constantCoeff_apply]
    · rw [sub_zero]; exact (hδ m).1 I,
   by simp [constantCoeff_translate]⟩

lemma comp_eq_subst_translate {δ : Fin j → series j F} (hδ : unitIntervalSet δ) {f : series j F} (hf : IsBounded f) :
    comparison δ f = subst (derivativeAtZero δ) (comparison (recenter fun m => constantCoeff (δ m)) f) := by
  set c : Fin j → F := fun m => constantCoeff (δ m) with hcdef
  have hc : IsInDomain c := fun m => (hδ m).2
  obtain ⟨ρ, h0, h1, hr⟩ := exists_radius hc
  have hA : IsAdmissible ρ (derivativeAtZero δ) := isAdmissible_mono (admissible_translate hδ) h0
  have hR : IsAdmissible ρ (recenter c) := isAdmissible_recenter h1.le hr
  rw [← comp_eq_subst (constantCoeff_translate δ), comp_comp hA hR h0 h1 hf]
  congr 1; funext m
  rw [recenter, comp_add hA h0 h1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X, derivativeAtZero]
  simp [hcdef]

variable {β : Fin j → series j F} (hβ : ∀ m, IsBounded (β m)) {c : Fin j → F} (hc : IsInDomain c)
  (hfib : ∀ m, evalAt c (β m) = constantCoeff (β m))
  {κ : F} (hκ : κ ≠ 0) {s : Fin j → series j F} (hs0 : ∀ m, constantCoeff (s m) = 0)
include hβ hc hfib hκ hs0

lemma hasSubst_f : HasSubst fun a => C κ * baseChange β c a :=
  hasSubst_of_constantCoeff_zero fun a => by
    rw [map_mul, constantCoeff_baseChange hβ hc hfib, mul_zero]

lemma hasSubst_h : HasSubst fun a => C κ * boundaryAtZero β a :=
  hasSubst_of_constantCoeff_zero fun a => by rw [map_mul, constantCoeff_dilate, mul_zero]

lemma deckTransformation_iff {δ : Fin j → series j F} (hδ : unitIntervalSet δ) (hδc : ∀ m, constantCoeff (δ m) = c m) (m : Fin j) :
    comparison δ (β m) = β m ↔ subst (derivativeAtZero δ) (baseChange β c m) = boundaryAtZero β m := by
  have hcd : (fun m => constantCoeff (δ m)) = c := funext hδc
  have hS : HasSubst (derivativeAtZero δ) := hasSubst_of_constantCoeff_zero (constantCoeff_translate δ)
  rw [comp_eq_subst_translate hδ (hβ m), hcd, baseChange, boundaryAtZero, subst_sub hS, subst_C]
  constructor
  · intro h; rw [h]
  · intro h; exact sub_left_injective h

lemma deckTransformation_unique (hinv : ∀ m, subst (fun a => C κ * baseChange β c a) (s m) = X m)
    {δ : Fin j → series j F} (hδ : unitIntervalSet δ) (hδc : ∀ m, constantCoeff (δ m) = c m)
    (hdeck : ∀ m, comparison δ (β m) = β m) (m : Fin j) :
    δ m = C (c m) + subst (fun a => C κ * boundaryAtZero β a) (s m) := by
  have hS : HasSubst (derivativeAtZero δ) := hasSubst_of_constantCoeff_zero (constantCoeff_translate δ)
  have h1 : ∀ a, subst (derivativeAtZero δ) (C κ * baseChange β c a) = C κ * boundaryAtZero β a := fun a => by
    rw [subst_mul hS, subst_C, (deckTransformation_iff hβ hc hfib hκ hs0 hδ hδc a).1 (hdeck a)]
  have h2 : derivativeAtZero δ m = subst (fun a => C κ * boundaryAtZero β a) (s m) := by
    calc derivativeAtZero δ m = subst (derivativeAtZero δ) (X m) := (subst_X hS m).symm
      _ = subst (derivativeAtZero δ) (subst (fun a => C κ * baseChange β c a) (s m)) := by rw [hinv]
      _ = _ := by
        rw [subst_comp_subst_apply (hasSubst_f hβ hc hfib hκ hs0) hS]
        simp only [h1]
  rw [← h2, derivativeAtZero, hδc]; ring

lemma deckTransformation_exists (hinv2 : ∀ m, subst s (C κ * baseChange β c m) = X m)
    (hD : unitIntervalSet fun m => C (c m) + subst (fun a => C κ * boundaryAtZero β a) (s m)) (m : Fin j) :
    comparison (fun m => C (c m) + subst (fun a => C κ * boundaryAtZero β a) (s m)) (β m) = β m := by
  set D : Fin j → series j F := fun m => C (c m) + subst (fun a => C κ * boundaryAtZero β a) (s m) with hDdef
  have hh := hasSubst_h hβ hc hfib hκ hs0
  have hD0 : ∀ m, constantCoeff (subst (fun a => C κ * boundaryAtZero β a) (s m)) = 0 := fun m =>
    constantCoeff_subst_eq_zero hh (fun a => by rw [map_mul, constantCoeff_dilate, mul_zero]) (hs0 m)
  have hDc : ∀ m, constantCoeff (D m) = c m := fun m => by simp [hDdef, hD0 m]
  have hdz : derivativeAtZero D = fun m => subst (fun a => C κ * boundaryAtZero β a) (s m) := by
    funext m; show D m - C (constantCoeff (D m)) = _; rw [hDc m]; simp [hDdef]
  refine (deckTransformation_iff hβ hc hfib hκ hs0 hD hDc m).2 ?_
  have hS0 : HasSubst s := hasSubst_of_constantCoeff_zero hs0
  have hS : HasSubst (derivativeAtZero D) := hasSubst_of_constantCoeff_zero (constantCoeff_translate D)
  have h1 : subst (derivativeAtZero D) (C κ * baseChange β c m) = C κ * boundaryAtZero β m := by
    rw [hdz, ← subst_comp_subst_apply hS0 hh, hinv2, subst_X hh]
  rw [subst_mul hS, subst_C] at h1
  have := congrArg (fun x => C κ⁻¹ * x) h1
  simpa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hκ] using this

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
