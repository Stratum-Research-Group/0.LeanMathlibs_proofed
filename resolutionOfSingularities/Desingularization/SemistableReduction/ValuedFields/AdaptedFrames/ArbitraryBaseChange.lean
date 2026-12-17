import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckBaseChange
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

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

include hi hM hΦ honto hsph in
omit [Infinite (IsLocalRing.ResidueField (SeriesComposition.stalk Q))] in
lemma hasFrame_baseChange (hA : analyticFrame S hj) : HasFrobeniusLift S' hj := by
  intro r h'
  obtain ⟨r', A, B, hF⟩ := isAdmissibleFrame_of hA (fun l => fromModule hM (h' l))
  have hF' := isAdmissibleFrame_baseChange hi hM hΦ honto hsph hF
  have eh : h' = fun l => toModule hM (fromModule hM (h' l)) :=
    funext fun l => (toModel_fromModel hM (h' l)).symm
  rw [eh]
  exact ⟨r', _, _, hF'⟩

include hi hΦ in
lemma constantNorm_baseChange (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj))) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S' hj)) := by
  rw [show beta S' hj = fun m => map i (beta S hj m) from funext (comparisonMap_baseChange hΦ), jacobian_map]
  exact constantNorm_map i hi hJ

include hi hM hΦ honto hsph hontoQ

theorem baseChange_arbitrary (hA : analyticFrame S hj) (hE : ExistsDeckTransformation S hj) (hac : IsAlgClosed P) (hFZ : FiniteZeros.{u})
    (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian (beta S hj))) (hHom' : ballHom S' hj) (hG' : invariantPoints S') :
    (∀ δ', IsDeckTransformation S' hj δ' ↔ ∃ δ, IsDeckTransformation S hj δ ∧ δ' = fun m => map i (δ m)) ∧
    ∀ a a', IsInSameBlock S' hj a a' ↔ IsInDomain a ∧ ∃ δ', IsDeckTransformation S' hj δ' ∧ a' = fun m => evalAt a (δ' m) := by
  have hA' := hasFrame_baseChange hi hM hΦ honto hsph hA
  have hJ' := constantNorm_baseChange hi hΦ hJ
  have hE' := zeroExtension_baseChange hi hM hΦ honto hsph hontoQ hA hA' hE hac hFZ hJ
  have h0D : IsInDomain (0 : Fin j → Q) := fun m => by simp
  refine ⟨fun δ' => ⟨fun hδ' => ?_, ?_⟩,
    fun a a' => ⟨fun hs => ⟨hs.1.1, exists_deck hontoQ hHom' hG' hE' hs⟩, ?_⟩⟩
  · obtain ⟨y, hzy, hy⟩ := partner_baseChange hi hM hΦ honto hsph hontoQ hac hFZ hJ
      (isInSameBlock_of_isDeckTransformation hontoQ hA' hδ' h0D)
    obtain ⟨δ₀, hδ₀, hc, hβ, hs⟩ := hE y hy
    have hd := isDeckTransformation_of_isInSameBlock honto hδ₀ hβ hs
    have hd' := deck_baseChange hi hM hΦ honto hsph hontoQ hA hd
    refine ⟨δ₀, hd, automorphism_unique (fun m => hasBoundedCoeffs_comparisonMap m) hJ' hδ'.1 hd'.1
      (fun m => by rw [hδ'.2.1, hd'.2.1]) h0D fun m => ?_⟩
    have hm := congr_fun hzy m
    rw [hm, evalAt_zero_map, eval_zero_point, (hc m).1]
  · rintro ⟨δ, hδ, rfl⟩
    exact deck_baseChange hi hM hΦ honto hsph hontoQ hA hδ
  · rintro ⟨ha, δ', hδ', rfl⟩
    exact isInSameBlock_of_isDeckTransformation hontoQ hA' hδ' ha

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
