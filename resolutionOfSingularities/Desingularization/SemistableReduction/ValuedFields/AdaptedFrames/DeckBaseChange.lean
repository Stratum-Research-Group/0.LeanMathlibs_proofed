import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.WeightNormBaseChange
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PartnerRange
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j : ℕ} {i : P →+* Q}

lemma evalAt_zero_map [CompleteSpace P] [CompleteSpace Q] (f : series j P) :
    evalAt (0 : Fin j → Q) (map i f) = i (evalAt 0 f) := by
  rw [eval_zero_point, eval_zero_point, constantCoeff_map]

lemma norm_pi_map (hi : ∀ x, ‖i x‖ = ‖x‖) (y : Fin j → P) : ‖fun m => i (y m)‖ = ‖y‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => by rw [hi]; exact norm_le_pi_norm y m
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => by
      rw [← hi]; exact norm_le_pi_norm (fun m => i (y m)) m

end

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : ChartPredatum p ι t j} {S' : ChartPredatum p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk P))]
  (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk Q))]
include hi hM hΦ honto hsph hontoQ

theorem deck_baseChange (hA : analyticFrame S hj) {δ : Fin j → series j P} (hδ : IsDeckTransformation S hj δ) :
    IsDeckTransformation S' hj fun m => map i (δ m) := by
  refine ⟨isAutomorphism_map i hi hδ.1, fun m => ?_, fun r c h' hc => ?_⟩
  · rw [comparisonMap_baseChange hΦ, comp_map i hi hδ.1 (hasBoundedCoeffs_comparisonMap m), hδ.2.1 m]
  · have eh : h' = fun l => toModule hM (fromModule hM (h' l)) := funext fun l => (toModel_fromModel hM (h' l)).symm
    rw [eh]
    obtain ⟨σ, hσ, h1, h2⟩ := deck_inv hδ
    refine le_antisymm (weightNorm_le_baseChange hi hM hΦ honto hsph hontoQ hA hδ c hc _) ?_
    have hDA := isAutomorphism_map i hi hδ.1
    have hSA := isAutomorphism_map i hi hσ.1
    have e : ∀ l, c l = comparison (fun m => map i (σ m)) (comparison (fun m => map i (δ m)) (c l)) := fun l => by
      rw [comp_comp hSA hDA (hc l)]
      have : (fun m => comparison (fun m => map i (σ m)) (map i (δ m))) = fun m => X m := funext fun m => by
        rw [comp_map i hi hσ.1 (hδ.1.1 m).1.isBounded, h2, map_X]
      rw [this, SeriesComposition.comp_X_eq_self]
    calc chartWeight S' hj c _ = chartWeight S' hj (fun l => comparison (fun m => map i (σ m)) (comparison (fun m => map i (δ m)) (c l))) _ := by
          congr 1; exact funext e
      _ ≤ _ := weightNorm_le_baseChange hi hM hΦ honto hsph hontoQ hA hσ _ (fun l => hasBoundedCoeffs_comp hDA (hc l)) _

lemma partner_baseChange (hac : IsAlgClosed P) (hFZ : FiniteZeros.{u}) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj)))
    {z : Fin j → Q} (hz : IsInSameBlock S' hj 0 z) :
    ∃ y : Fin j → P, z = (fun m => i (y m)) ∧ IsInSameBlock S hj 0 y := by
  have hzD : IsInDomain z := hz.1.2.1
  have hzβ : ∀ m, evalAt z (map i (beta S hj m)) = i (evalAt 0 (beta S hj m)) := fun m => by
    have := hz.1.2.2 m
    rw [comparisonMap_baseChange hΦ, evalAt_zero_map] at this; exact this.symm
  have hr := partner_mem_range hac honto hFZ i hi (fun m => hasBoundedCoeffs_comparisonMap m) hJ hzD hzβ
  choose y hy using hr
  have hzy : z = fun m => i (y m) := funext fun m => (hy m).symm
  refine ⟨y, hzy, sameFiber_descend hi hM hΦ ?_⟩
  have e0 : (fun m => i ((0 : Fin j → P) m)) = (0 : Fin j → Q) := funext fun m => by simp
  rw [← hzy, e0]; exact hz

lemma zeroExtension_baseChange (hA : analyticFrame S hj) (hA' : HasFrobeniusLift S' hj) (hE : ExistsDeckTransformation S hj) (hac : IsAlgClosed P) (hFZ : FiniteZeros.{u})
    (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj))) : ExistsDeckTransformation S' hj := by
  intro z hz
  obtain ⟨y, rfl, hy⟩ := partner_baseChange hi hM hΦ honto hsph hontoQ hac hFZ hJ hz
  obtain ⟨δ₀, hδ₀, hc, hβ, hs⟩ := hE y hy
  have hd := isDeckTransformation_of_isInSameBlock honto hδ₀ hβ hs
  have hd' := deck_baseChange hi hM hΦ honto hsph hontoQ hA hd
  refine ⟨fun m => map i (δ₀ m), hd'.1, fun m => ⟨?_, ?_⟩, hd'.2.1, fun x hx => isInSameBlock_of_isDeckTransformation hontoQ hA' hd' hx⟩
  · rw [constantCoeff_map, (hc m).1]
  · rw [norm_pi_map hi, ← map_X i m, ← map_sub, supNorm_map i hi]; exact (hc m).2

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
