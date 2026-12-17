import Desingularization.SemistableReduction.LevelSubgroups.ClosedIntermediateFields
import Desingularization.SemistableReduction.LevelSubgroups.FinitenessOfBoundedDecks
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  (S : PowerSeriesModel p η t j) (hj : j ≤ n) (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖)
  (hfix : ∀ h I, g (coeff I (S.Φ h)) = coeff I (S.Φ h))
include hg hfix

lemma map_fiberCoeff_eq_self (h : S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    map (g : P →+* P) (frameCoeff hj (S.Φ h) I) = frameCoeff hj (S.Φ h) I := by
  ext J
  rw [coeff_map]
  exact hfix h _

lemma fiberAt_map_algEquiv {a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (h : S.M) :
    restrictFiberAt hj (fun i => g (a₀ i)) (S.Φ h) = map (g : P →+* P) (restrictFiberAt hj a₀ (S.Φ h)) := by
  ext I
  rw [coeff_map]
  show Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (frameCoeff hj (S.Φ h) I) = g (Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (frameCoeff hj (S.Φ h) I))
  have key := PointwiseOrthonormalFrame.eval_map (g : P →+* P) hg ha (hasBoundedCoeffs_fiberCoeff_embedding S hj h I)
  rw [map_fiberCoeff_eq_self S hj g hg hfix] at key
  exact key

lemma fiberNorm_map_algEquiv {a₀ : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    fiberCombinationSupNorm S hj (fun i => g (a₀ i)) (fun s => g (c s)) h = fiberCombinationSupNorm S hj a₀ c h := by
  unfold fiberCombinationSupNorm
  simp only [fiberAt_map_algEquiv S hj g hg hfix ha]
  have hsum : ∑ s, g (c s) • map (g : P →+* P) (restrictFiberAt hj a₀ (S.Φ (h s))) =
      map (g : P →+* P) (∑ s, c s • restrictFiberAt hj a₀ (S.Φ (h s))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext I
    simp [coeff_map, map_mul]
  rw [hsum, PointwiseOrthonormalFrame.supNorm_map (g : P →+* P) hg]

theorem sameFiberNorm_zero_map_algEquiv {a' : Fin j → P} (hsb : HasSameFiberSupNorms S hj 0 a') :
    HasSameFiberSupNorms S hj 0 fun i => g (a' i) := by
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := hsb.1.2.1
  have hga : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun i => g (a' i) := fun m => by rw [hg]; exact ha' m
  have hβ : ∀ m, map (g : P →+* P) (baseMap S hj m) = baseMap S hj m := fun m =>
    map_fiberCoeff_eq_self S hj g hg hfix _ 0
  have hβb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) := fun m => hasBoundedCoeffs_fiberCoeff_embedding S hj _ 0
  refine ⟨⟨h0, hga, fun m => ?_⟩, fun r c h => ?_⟩
  · have e1 := PointwiseOrthonormalFrame.eval_map (g : P →+* P) hg ha' (hβb m)
    have e0 := PointwiseOrthonormalFrame.eval_map (g : P →+* P) hg h0 (hβb m)
    rw [hβ] at e1 e0
    simp only [Pi.zero_apply, map_zero] at e0
    calc Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap S hj m) = g (Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap S hj m)) := e0
      _ = g (Desingularization.NonarchimedeanAnalysis.evalTsum a' (baseMap S hj m)) := by rw [hsb.1.2.2 m]
      _ = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a' i)) (baseMap S hj m) := e1.symm
  · have e1 := fiberNorm_map_algEquiv S hj g hg hfix ha' (fun s => g.symm (c s)) h
    have e0 := fiberNorm_map_algEquiv S hj g hg hfix h0 (fun s => g.symm (c s)) h
    simp only [RingEquiv.apply_symm_apply, Pi.zero_apply, map_zero] at e1 e0
    rw [e1, ← hsb.2 r _ h]
    exact e0

end
end Desingularization.SemistableReduction.AnalyticFrames.DeckConstruction
