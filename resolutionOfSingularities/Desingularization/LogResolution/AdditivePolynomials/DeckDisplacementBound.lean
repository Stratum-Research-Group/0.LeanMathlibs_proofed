import Desingularization.LogResolution.AdditivePolynomials.DeckTransformationExistence
import Desingularization.CompleteValuedFields.SeparableZerosDefs
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

lemma isDeckTransformation_comp {δ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) (hδ' : IsDeckTransformation S hj δ') :
    IsDeckTransformation S hj fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m) := by
  refine ⟨isPolydiscAutomorphism_comp hδ.1 hδ'.1, fun m => ?_, fun r c h hc => ?_⟩
  · rw [← comp_comp_of_hasBoundedCoeffs hδ.1 hδ'.1 (hasBoundedCoeffs_baseMap m), hδ'.2.1, hδ.2.1]
  · have e : (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (δ' m)) (c s)) = fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (c s)) :=
      funext fun s => (comp_comp_of_hasBoundedCoeffs hδ.1 hδ'.1 (hc s)).symm
    rw [e, hδ.2.2 r _ h fun s => hasBoundedCoeffs_comp hδ'.1 (hc s), hδ'.2.2 r c h hc]

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

lemma supNorm_sub_X_le_norm_evalTsum_zero (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) :
    ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m)‖ := by
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  obtain ⟨δ₀, hδ₀, hc, hβ, hs⟩ := hE _ (sameBlock_of_isDeckTransformation honto (hasPointwiseOrthonormalFrames_of_hasAnalyticFrames hA) hδ h0D)
  have hd₀ := isDeckTransformation_of_sameBlock honto hδ₀ hβ hs
  have e : δ₀ = δ := eq_of_evalTsum_eq_of_comp_eq (fun m => hasBoundedCoeffs_baseMap m) hJ hd₀.1 hδ.1 (fun m => by rw [hβ, hδ.2.1]) h0D
    (fun m => by rw [evalTsum_zero_eq_constantCoeff, (hc m).1])
  intro m
  have := (hc m).2
  rw [e] at this
  exact this

lemma displacement_le_norm_evalTsum_zero (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) : displacement δ ≤ ‖fun m => Desingularization.NonarchimedeanAnalysis.evalTsum 0 (δ m)‖ :=
  Real.iSup_le (supNorm_sub_X_le_norm_evalTsum_zero honto hA hE hJ hδ) (norm_nonneg _)

lemma displacement_lt_one (hA : HasAnalyticFrames S hj) (hE : ExistsDeckAtOrigin S hj) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)))
    {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) : displacement δ < 1 := by
  refine (displacement_le_norm_evalTsum_zero honto hA hE hJ hδ).trans_lt ?_
  rw [pi_norm_lt_iff zero_lt_one]
  intro m
  rw [evalTsum_zero_eq_constantCoeff]
  exact (hδ.1.1 m).2

omit honto [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))] in
lemma norm_constantCoeff_le_displacement {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ) (m : Fin j) :
    ‖constantCoeff (δ m)‖ ≤ displacement δ := by
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ.1 m).1.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have h1 : ‖constantCoeff (δ m)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
    simpa using this
  unfold displacement
  exact h1.trans (le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)) (Set.finite_range _).bddAbove m)

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
