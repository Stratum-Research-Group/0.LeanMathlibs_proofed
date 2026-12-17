import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.InitialTerms
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance

open Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

lemma eval_comp_algEquiv {δ : Fin j → series j Q} (hδ : IsAutomorphism δ) {a : Fin j → Q} (ha : IsInDomain a)
    {f : series j Q} (hf : IsBounded f) : evalAt a (comparison δ f) = evalAt (eval δ a) f := by
  obtain ⟨ρ1, h10, h11, hA⟩ := isAdmissible_of_isAutomorphism hδ
  obtain ⟨ρ2, h20, h21, hr⟩ := exists_radius ha
  have hA' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible (max ρ1 ρ2) δ := isAdmissible_mono hA (le_max_left _ _)
  have hr' : ∀ m, ‖a m‖ ≤ max ρ1 ρ2 := fun m => (hr m).trans (le_max_right _ _)
  exact evalAt_comp hA' (le_max_of_le_left h10) (max_lt h11 h21) hr' hf

lemma initialTerm_eval_algEquiv {δ : Fin j → series j Q} (hδ : IsAutomorphism δ) {a : Fin j → Q} (ha : IsInDomain a) :
    IsInDomain (eval δ a) := by
  obtain ⟨ρ1, h10, h11, hA⟩ := isAdmissible_of_isAutomorphism hδ
  obtain ⟨ρ2, h20, h21, hr⟩ := exists_radius ha
  have hA' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible (max ρ1 ρ2) δ := isAdmissible_mono hA (le_max_left _ _)
  have hr' : ∀ m, ‖a m‖ ≤ max ρ1 ρ2 := fun m => (hr m).trans (le_max_right _ _)
  have hlt : max ρ1 ρ2 < 1 := max_lt h11 h21
  exact fun m =>
    (norm_evalAt_le hA' (le_max_of_le_left h10) hlt.le hr' m).trans_lt hlt

theorem mem_fiber_iff {w : Fin j → series j Q} (hwI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (w m)) (hw0 : ∀ m, constantCoeff (w m) = 0)
    (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian w)) {D : Set (Fin j → series j Q)}
    (hD : ∀ δ ∈ D, IsAutomorphism δ ∧ ∀ m, comparison δ (w m) = w m) {N : ℕ} (hN : D.encard = N)
    (hfib : ∀ z : Fin j → Q, {x | IsInDomain x ∧ ∀ m, evalAt x (w m) = z m}.encard ≤ N)
    {a a' : Fin j → Q} (ha : IsInDomain a) (ha' : IsInDomain a') :
    (∀ m, evalAt a (w m) = evalAt a' (w m)) ↔ ∃ δ ∈ D, a' = eval δ a := by
  constructor
  · intro h
    set F := {x : Fin j → Q | IsInDomain x ∧ ∀ m, evalAt x (w m) = evalAt a (w m)} with hF
    set O := (fun δ => eval δ a) '' D with hO
    have hOF : O ⊆ F := by
      rintro _ ⟨δ, hδ, rfl⟩
      refine ⟨initialTerm_eval_algEquiv (hD δ hδ).1 ha, fun m => ?_⟩
      rw [← eval_comp_algEquiv (hD δ hδ).1 ha (hwI m).isBounded, (hD δ hδ).2 m]
    have hinj : Set.InjOn (fun δ => eval δ a) D := fun δ hδ δ' hδ' he =>
      point_injective hwI hw0 hJ (hD δ hδ).1 (hD δ' hδ').1 (hD δ hδ).2 (hD δ' hδ').2 ha
        (fun m => congrFun he m)
    have hOenc : O.encard = N := by rw [hO, hinj.encard_image, hN]
    have hFle : F.encard ≤ N := hfib _
    have hOfin : O.Finite := Set.finite_of_encard_eq_coe hOenc
    have hFO : O = F := hOfin.eq_of_subset_of_encard_le hOF (by rw [hOenc]; exact hFle)
    have hmem : a' ∈ F := ⟨ha', fun m => (h m).symm⟩
    rw [← hFO] at hmem
    obtain ⟨δ, hδ, e⟩ := hmem
    exact ⟨δ, hδ, e.symm⟩
  · rintro ⟨δ, hδ, rfl⟩ m
    rw [← eval_comp_algEquiv (hD δ hδ).1 ha (hwI m).isBounded, (hD δ hδ).2 m]

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance
