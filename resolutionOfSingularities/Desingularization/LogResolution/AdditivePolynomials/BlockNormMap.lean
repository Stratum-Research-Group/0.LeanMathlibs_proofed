import Desingularization.LogResolution.AdditivePolynomials.ClosedSubfieldEvaluation
import Desingularization.LogResolution.AdditivePolynomials.DeckFiniteness
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.DeckExistence
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  (S : TangentModelData p η t j) (hj : j ≤ n) (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖)
  (hfix : ∀ h I, g (coeff I (S.Φ h)) = coeff I (S.Φ h))
include hg hfix

lemma map_fiberCoeff_seriesMap (h : S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    map (g : P →+* P) (fiberCoeff hj (S.Φ h) I) = fiberCoeff hj (S.Φ h) I := by
  ext J
  rw [coeff_map]
  exact hfix h _

lemma fiberAt_map_eq_map_fiberAt {a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (h : S.M) :
    restrictToFiberAt hj (fun i => g (a₀ i)) (S.Φ h) = map (g : P →+* P) (restrictToFiberAt hj a₀ (S.Φ h)) := by
  ext I
  rw [coeff_map]
  show Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (fiberCoeff hj (S.Φ h) I) = g (Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (fiberCoeff hj (S.Φ h) I))
  have key := PointwiseOrthonormalFrame.evalTsum_map (g : P →+* P) hg ha (hasBoundedCoeffs_fiberCoeff_seriesMap S hj h I)
  rw [map_fiberCoeff_seriesMap S hj g hg hfix] at key
  exact key

lemma blockNorm_map_eq {a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    blockNorm S hj (fun i => g (a₀ i)) (fun s => g (c s)) h = blockNorm S hj a₀ c h := by
  unfold blockNorm
  simp only [fiberAt_map_eq_map_fiberAt S hj g hg hfix ha]
  have hsum : ∑ s, g (c s) • map (g : P →+* P) (restrictToFiberAt hj a₀ (S.Φ (h s))) =
      map (g : P →+* P) (∑ s, c s • restrictToFiberAt hj a₀ (S.Φ (h s))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext I
    simp [coeff_map, map_mul]
  rw [hsum, PointwiseOrthonormalFrame.supNorm_map (g : P →+* P) hg]

theorem sameBlock_zero_map {a' : Fin j → P} (hsb : SameBlock S hj 0 a') :
    SameBlock S hj 0 fun i => g (a' i) := by
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := hsb.1.2.1
  have hga : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (a' i) := fun m => by rw [hg]; exact ha' m
  have hβ : ∀ m, map (g : P →+* P) (baseMap S hj m) = baseMap S hj m := fun m =>
    map_fiberCoeff_seriesMap S hj g hg hfix _ 0
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) := fun m => hasBoundedCoeffs_fiberCoeff_seriesMap S hj _ 0
  refine ⟨⟨h0, hga, fun m => ?_⟩, fun r c h => ?_⟩
  · have e1 := PointwiseOrthonormalFrame.evalTsum_map (g : P →+* P) hg ha' (hβb m)
    have e0 := PointwiseOrthonormalFrame.evalTsum_map (g : P →+* P) hg h0 (hβb m)
    rw [hβ] at e1 e0
    simp only [Pi.zero_apply, map_zero] at e0
    calc Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap S hj m) = g (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap S hj m)) := e0
      _ = g (Desingularization.NonarchimedeanAnalysis.evalTsum a' (baseMap S hj m)) := by rw [hsb.1.2.2 m]
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a' i)) (baseMap S hj m) := e1.symm
  · have e1 := blockNorm_map_eq S hj g hg hfix ha' (fun s => g.symm (c s)) h
    have e0 := blockNorm_map_eq S hj g hg hfix h0 (fun s => g.symm (c s)) h
    simp only [RingEquiv.apply_symm_apply, Pi.zero_apply, map_zero] at e1 e0
    rw [e1, ← hsb.2 r _ h]
    exact e0

end
end Desingularization.LogResolution.AnalyticFrames.DeckExistence
