import Desingularization.LogResolution.AdditivePolynomials.DeckTransformationMap
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : TangentModelData p ι t j} {S' : TangentModelData p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))]

include hi hM hΦ honto hsph in
omit [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))] in
lemma hasPointwiseOrthonormalFrames_baseChange (hA : HasAnalyticFrames S hj) : HasPointwiseOrthonormalFrames S' hj := by
  intro r h'
  obtain ⟨r', A, B, hF⟩ := exists_isPointwiseOrthonormalFrame hA (fun l => castModelSymm hM (h' l))
  have := isPointwiseOrthonormalFrame_map hi hM hΦ honto hsph hF
  have eh : h' = fun l => castModel hM (castModelSymm hM (h' l)) :=
    funext fun l => (castModel_castModelSymm hM (h' l)).symm
  rw [eh]
  exact ⟨r', _, _, this⟩

include hi hΦ in
lemma hasConstantNorm_jacobian_baseChange (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj))) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S' hj)) := by
  rw [show baseMap S' hj = fun m => map i (baseMap S hj m) from funext (baseMap_eq_map hΦ), jacobian_map]
  exact hasConstantNorm_map i hi hJ

include hi hM hΦ honto hsph hontoQ

theorem isDeckTransformation_map_iff_and_sameBlock_iff (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hac : IsAlgClosed P) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u})
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj))) (hHom' : IsometriesTransitiveOnBlocks S' hj) (hG' : PolydiscPointsGeneric S') :
    (∀ δ', IsDeckTransformation S' hj δ' ↔ ∃ δ, IsDeckTransformation S hj δ ∧ δ' = fun m => map i (δ m)) ∧
    ∀ a a', SameBlock S' hj a a' ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∃ δ', IsDeckTransformation S' hj δ' ∧ a' = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (δ' m) := by
  have hA' := hasPointwiseOrthonormalFrames_baseChange hi hM hΦ honto hsph hA
  have hJ' := hasConstantNorm_jacobian_baseChange hi hΦ hJ
  have hE' := existsDeckAtOrigin_map hi hM hΦ honto hsph hontoQ hA hA' hE hac hFZ hJ
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → Q) := fun m => by simp
  refine ⟨fun δ' => ⟨fun hδ' => ?_, ?_⟩,
    fun a a' => ⟨fun hs => ⟨hs.1.1, exists_isDeckTransformation_of_sameBlock hontoQ hHom' hG' hE' hs⟩, ?_⟩⟩
  · obtain ⟨y, hzy, hy⟩ := exists_sameBlock_zero_of_sameBlock_map hi hM hΦ honto hsph hontoQ hac hFZ hJ
      (sameBlock_of_isDeckTransformation hontoQ hA' hδ' h0D)
    obtain ⟨δ₀, hδ₀, hc, hβ, hs⟩ := hE y hy
    have hd := isDeckTransformation_of_sameBlock honto hδ₀ hβ hs
    have hd' := isDeckTransformation_map hi hM hΦ honto hsph hontoQ hA hd
    refine ⟨δ₀, hd, eq_of_evalTsum_eq_of_comp_eq (fun m => hasBoundedCoeffs_baseMap m) hJ' hδ'.1 hd'.1
      (fun m => by rw [hδ'.2.1, hd'.2.1]) h0D fun m => ?_⟩
    have := congr_fun hzy m
    rw [this, evalTsum_zero_map, evalTsum_zero_eq_constantCoeff, (hc m).1]
  · rintro ⟨δ, hδ, rfl⟩
    exact isDeckTransformation_map hi hM hΦ honto hsph hontoQ hA hδ
  · rintro ⟨ha, δ', hδ', rfl⟩
    exact sameBlock_of_isDeckTransformation hontoQ hA' hδ' ha

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
