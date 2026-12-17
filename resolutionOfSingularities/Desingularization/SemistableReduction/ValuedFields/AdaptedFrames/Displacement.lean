import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckTransformationUniqueness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Conductor
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {hj : j ≤ n}

lemma deck_mul {δ δ' : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) (hδ' : IsDeckTransformation S hj δ') :
    IsDeckTransformation S hj fun m => comparison δ (δ' m) := by
  refine ⟨isAutomorphism_comp hδ.1 hδ'.1, fun m => ?_, fun r c h hc => ?_⟩
  · rw [← comp_comp hδ.1 hδ'.1 (hasBoundedCoeffs_comparisonMap m), hδ'.2.1, hδ.2.1]
  · have e : (fun s => comparison (fun m => comparison δ (δ' m)) (c s)) = fun s => comparison δ (comparison δ' (c s)) :=
      funext fun s => (comp_comp hδ.1 hδ'.1 (hc s)).symm
    rw [e, hδ.2.2 r _ h fun s => hasBoundedCoeffs_comp hδ'.1 (hc s), hδ'.2.2 r c h hc]

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
include honto

lemma deck_eq_zeroExtension (hA : analyticFrame S hj) (hE : ExistsDeckTransformation S hj) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj)))
    {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) :
    ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m) ≤ ‖fun m => evalAt 0 (δ m)‖ := by
  have h0D : IsInDomain (0 : Fin j → P) := fun m => by simp
  obtain ⟨δ₀, hδ₀, hc, hβ, hs⟩ := hE _ (isInSameBlock_of_isDeckTransformation honto (hasFrame_of hA) hδ h0D)
  have hd₀ := isDeckTransformation_of_isInSameBlock honto hδ₀ hβ hs
  have e : δ₀ = δ := automorphism_unique (fun m => hasBoundedCoeffs_comparisonMap m) hJ hd₀.1 hδ.1 (fun m => by rw [hβ, hδ.2.1]) h0D
    (fun m => by rw [eval_zero_point, (hc m).1])
  intro m
  have := (hc m).2
  rw [e] at this
  exact this

lemma displacement_le (hA : analyticFrame S hj) (hE : ExistsDeckTransformation S hj) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj)))
    {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ ≤ ‖fun m => evalAt 0 (δ m)‖ :=
  Real.iSup_le (deck_eq_zeroExtension honto hA hE hJ hδ) (norm_nonneg _)

lemma displacement_lt (hA : analyticFrame S hj) (hE : ExistsDeckTransformation S hj) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj)))
    {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ < 1 := by
  refine (displacement_le honto hA hE hJ hδ).trans_lt ?_
  rw [pi_norm_lt_iff zero_lt_one]
  intro m
  rw [eval_zero_point]
  exact (hδ.1.1 m).2

omit honto [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))] in
lemma norm_const_le_displacement {δ : Fin j → series j P} (hδ : IsAutomorphism δ) (m : Fin j) :
    ‖constantCoeff (δ m)‖ ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ := by
  have hb : IsBounded (δ m - X m) := SeriesComposition.hasBoundedCoeffs_sub (hδ.1 m).1.isBounded (SeriesComposition.hasBoundedCoeffs_X m)
  have h1 : ‖constantCoeff (δ m)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m) := by
    have := SeriesComposition.norm_coeff_le_supNorm hb 0
    simpa using this
  unfold Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm
  exact h1.trans (le_ciSup (f := fun m => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (δ m - X m)) (Set.finite_range _).bddAbove m)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
