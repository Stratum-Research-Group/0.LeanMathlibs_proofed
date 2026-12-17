import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RecenteredPartialDerivatives
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {j : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma fiber_of_deckTransformation {β : Fin j → series j F} (hβ : ∀ m, IsBounded (β m)) {δ : Fin j → series j F} (hδ : unitIntervalSet δ)
    (hdeck : ∀ m, comparison δ (β m) = β m) (m : Fin j) :
    evalAt (fun l => constantCoeff (δ l)) (β m) = constantCoeff (β m) := by
  rw [← constantCoeff_comp hδ (hβ m), hdeck]

theorem det_deckTransformation (hN : Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonPolygon.{u}) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : F, ‖a‖ = r)
    {β : Fin j → series j F} (hβ : ∀ m, IsBounded (β m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β))
    {δ₁ δ₂ : Fin j → series j F} (h₁ : unitIntervalSet δ₁) (h₂ : unitIntervalSet δ₂)
    (hc : ∀ m, constantCoeff (δ₁ m) = constantCoeff (δ₂ m))
    (hd₁ : ∀ m, comparison δ₁ (β m) = β m) (hd₂ : ∀ m, comparison δ₂ (β m) = β m) : δ₁ = δ₂ := by
  set c : Fin j → F := fun l => constantCoeff (δ₁ l) with hcdef
  have hcD : IsInDomain c := fun m => (h₁ m).2
  have hfib := fiber_of_deckTransformation hβ h₁ hd₁
  obtain ⟨κ, s, hκ, hs0, -, hinv⟩ := newton_root hN hon hβ hJ hcD hfib
  funext m
  rw [deckTransformation_unique hβ hcD hfib hκ hs0 hinv h₁ (fun _ => rfl) hd₁ m,
    deckTransformation_unique hβ hcD hfib hκ hs0 hinv h₂ (fun l => (hc l).symm) hd₂ m]

end

section
variable {j : ℕ} {F F' : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  [NormedField F'] [IsUltrametricDist F'] [CompleteSpace F'] (i : F →+* F') (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

lemma map_recenter (c : Fin j → F) (m : Fin j) : map i (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter c m) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter (fun l => i (c l)) m := by
  simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]

lemma map_dilate (β : Fin j → series j F) (m : Fin j) : map i (boundaryAtZero β m) = boundaryAtZero (fun l => map i (β l)) m := by
  simp [boundaryAtZero, constantCoeff_map]

lemma map_baseChange {β : Fin j → series j F} (hβ : ∀ m, IsBounded (β m)) {c : Fin j → F} (hc : IsInDomain c) (m : Fin j) :
    map i (baseChange β c m) = baseChange (fun l => map i (β l)) (fun l => i (c l)) m := by
  rw [baseChange, baseChange, map_sub, comp_map i hi (unitIntegral_recenter hc) (hβ m), map_C, constantCoeff_map]
  congr 2; funext l; exact map_recenter i hi c l

theorem exists_descent (hN : Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonPolygon.{u}) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : F, ‖a‖ = r)
    {β : Fin j → series j F} (hβ : ∀ m, IsBounded (β m)) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β))
    {c : Fin j → F} (hc : IsInDomain c) (hfib : ∀ m, evalAt c (β m) = constantCoeff (β m))
    {δ' : Fin j → series j F'} (hδ' : unitIntervalSet δ') (hδc : ∀ m, constantCoeff (δ' m) = i (c m))
    (hd' : ∀ m, comparison δ' (map i (β m)) = map i (β m)) :
    ∃ D : Fin j → series j F, unitIntervalSet D ∧ (∀ m, map i (D m) = δ' m) ∧
      (∀ m, constantCoeff (D m) = c m) ∧ ∀ m, comparison D (β m) = β m := by
  obtain ⟨κ, s, hκ, hs0, hinv2, hinv⟩ := newton_root hN hon hβ hJ hc hfib
  set D : Fin j → series j F := fun m => C (c m) + subst (fun a => C κ * boundaryAtZero β a) (s m) with hDdef
  have hh := hasSubst_h hβ hc hfib hκ hs0
  have hf := hasSubst_f hβ hc hfib hκ hs0
  have hβ' : ∀ m, IsBounded (map i (β m)) := fun m => isBounded_map i hi (hβ m)
  have hc' : IsInDomain fun l => i (c l) := fun m => by rw [hi]; exact hc m
  have hfib' : ∀ m, evalAt (fun l => i (c l)) (map i (β m)) = constantCoeff (map i (β m)) :=
    fun m => by rw [evalAt_map i hi hc (hβ m), hfib, constantCoeff_map]
  have hκ' : i κ ≠ 0 := by rw [← norm_ne_zero_iff, hi, norm_ne_zero_iff]; exact hκ
  have hs0' : ∀ m, constantCoeff (map i (s m)) = 0 := fun m => by rw [constantCoeff_map, hs0, map_zero]
  have hinv' : ∀ m, subst (fun a => C (i κ) * baseChange (fun l => map i (β l)) (fun l => i (c l)) a)
      (map i (s m)) = X m := fun m => by
    have := congrArg (MvPowerSeries.map i) (hinv m)
    rw [map_subst hf] at this
    simpa [map_baseChange i hi hβ hc] using this
  have hmapD : ∀ m, map i (D m) = δ' m := fun m => by
    rw [deckTransformation_unique hβ' hc' hfib' hκ' hs0' hinv' hδ' hδc hd' m, hDdef]
    simp only [map_add, map_C]
    rw [map_subst hh]
    simp [map_dilate i hi]
  have hD0 : ∀ m, constantCoeff (subst (fun a => C κ * boundaryAtZero β a) (s m)) = 0 := fun m =>
    constantCoeff_subst_eq_zero hh (fun a => by rw [map_mul, constantCoeff_dilate, mul_zero]) (hs0 m)
  have hDc : ∀ m, constantCoeff (D m) = c m := fun m => by simp [hDdef, hD0 m]
  have hDi : unitIntervalSet D := fun m => ⟨fun I => by
      have h := (hδ' m).1 I
      rw [← hmapD m, coeff_map, hi] at h; exact h,
    by rw [hDc]; exact hc m⟩
  exact ⟨D, hDi, hmapD, hDc, deckTransformation_exists hβ hc hfib hκ hs0 hinv2 hDi⟩

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DeckTransformations
