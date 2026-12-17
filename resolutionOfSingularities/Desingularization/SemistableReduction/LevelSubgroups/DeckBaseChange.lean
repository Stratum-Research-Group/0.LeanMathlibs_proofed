import Desingularization.SemistableReduction.LevelSubgroups.TensorSupNorm
import Desingularization.SemistableReduction.LevelSubgroups.RescalingPreimages
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j : ℕ} {i : P →+* Q}

lemma evalAt_zero_map [CompleteSpace P] [CompleteSpace Q] (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → Q) (map i f) = i (Desingularization.NonarchimedeanAnalysis.evalTsum 0 f) := by
  rw [eval_zero_eq_constantCoeff, eval_zero_eq_constantCoeff, constantCoeff_map]

lemma norm_pi_map_eq (hi : ∀ x, ‖i x‖ = ‖x‖) (y : Fin j → P) : ‖fun m => i (y m)‖ = ‖y‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => by
      rw [hi]; exact norm_le_pi_norm y m
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun m => by
      rw [← hi]; exact norm_le_pi_norm (fun m => i (y m)) m

end

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : PowerSeriesModel p ι t j} {S' : PowerSeriesModel p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))]
include hi hM hΦ honto hsph hontoQ

theorem isDeckTransformation_map (hA : HasAnalyticFrames S hj) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) :
    IsDeckTransformation S' hj fun m => map i (δ m) := by
  refine ⟨isAutomorphism_map i hi hδ.1, fun m => ?_, fun r c h' hc => ?_⟩
  · rw [baseMap_baseChange hΦ, comp_map i hi hδ.1 (isBounded_baseMap m), hδ.2.1 m]
  · have eh : h' = fun l => modelCast hM (modelCastSymm hM (h' l)) :=
      funext fun l => (modelCast_modelCastSymm hM (h' l)).symm
    rw [eh]
    obtain ⟨σ, hσ, h1, h2⟩ := exists_inverse_of_isDeckTransformation hδ
    refine le_antisymm (tensorSupNorm_comp_map_le hi hM hΦ honto hsph hontoQ hA hδ c hc _) ?_
    have hDA := isAutomorphism_map i hi hδ.1
    have hSA := isAutomorphism_map i hi hσ.1
    have e : ∀ l, c l = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (σ m)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (δ m)) (c l)) := fun l => by
      rw [comp_comp hSA hDA (hc l)]
      have : (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (σ m)) (map i (δ m))) = fun m => X m := funext fun m => by
        rw [comp_map i hi hσ.1 (hδ.1.1 m).1.hasBoundedCoeffs, h2, map_X]
      rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
    calc tensorSupNorm S' hj c _ = tensorSupNorm S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (σ m)) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (δ m)) (c l))) _ := by
          congr 1; exact funext e
      _ ≤ _ := tensorSupNorm_comp_map_le hi hM hΦ honto hsph hontoQ hA hσ _ (fun l => isBounded_comp hDA (hc l)) _

lemma exists_sameFiberNorm_zero_of_baseChange (hac : IsAlgClosed P) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {z : Fin j → Q} (hz : HasSameFiberSupNorms S' hj 0 z) :
    ∃ y : Fin j → P, z = (fun m => i (y m)) ∧ HasSameFiberSupNorms S hj 0 y := by
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := hz.1.2.1
  have hzβ : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (map i (baseMap S hj m)) = i (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap S hj m)) := fun m => by
    have := hz.1.2.2 m
    rw [baseMap_baseChange hΦ, evalAt_zero_map] at this; exact this.symm
  have hr := exists_preimage_of_evalAt_map_eq_evalAt_zero hac honto hFZ i hi (fun m => isBounded_baseMap m) hJ hzD hzβ
  choose y hy using hr
  have hzy : z = fun m => i (y m) := funext fun m => (hy m).symm
  refine ⟨y, hzy, sameFiberNorm_of_sameFiberNorm_baseChange hi hM hΦ ?_⟩
  have e0 : (fun m => i ((0 : Fin j → P) m)) = (0 : Fin j → Q) := funext fun m => by simp
  rw [← hzy, e0]; exact hz

lemma deckExistsAtOrigin_baseChange (hA : HasAnalyticFrames S hj) (hA' : HasPointwiseOrthonormalFrames S' hj) (hE : DeckExistsAtOrigin S hj) (hac : IsAlgClosed P) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u})
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj))) : DeckExistsAtOrigin S' hj := by
  intro z hz
  obtain ⟨y, rfl, hy⟩ := exists_sameFiberNorm_zero_of_baseChange hi hM hΦ honto hsph hontoQ hac hFZ hJ hz
  obtain ⟨δ₀, hδ₀, hc, hβ, hs⟩ := hE y hy
  have hd := isDeckTransformation_of_sameFiberNorm honto hδ₀ hβ hs
  have hd' := isDeckTransformation_map hi hM hΦ honto hsph hontoQ hA hd
  refine ⟨fun m => map i (δ₀ m), hd'.1, fun m => ⟨?_, ?_⟩, hd'.2.1,
    fun x hx => sameFiberNorm_of_isDeckTransformation hontoQ hA' hd' hx⟩
  · rw [constantCoeff_map, (hc m).1]
  · rw [norm_pi_map_eq hi, ← map_X i m, ← map_sub, supNorm_map i hi]; exact (hc m).2

end
end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
