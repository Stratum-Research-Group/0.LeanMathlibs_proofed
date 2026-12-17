import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FiniteDimensionalClosedness
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ScalarAction
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}
  (S : ChartPredatum p η t j) (hj : j ≤ n) (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖)
  (hfix : ∀ h I, g (coeff I (S.Φ h)) = coeff I (S.Φ h))
include hg hfix

lemma map_vectorCoeff_of_invariant (h : S.M) (I : valuationVector n j →₀ ℕ) :
    map (g : P →+* P) (coordinateValuation hj (S.Φ h) I) = coordinateValuation hj (S.Φ h) I := by
  ext J
  rw [coeff_map]
  exact hfix h _

lemma fiber_smul {a₀ : Fin j → P} (ha : IsInDomain a₀) (h : S.M) :
    fiberAt hj (fun i => g (a₀ i)) (S.Φ h) = map (g : P →+* P) (fiberAt hj a₀ (S.Φ h)) := by
  ext I
  rw [coeff_map]
  show evalAt (fun i => g (a₀ i)) (coordinateValuation hj (S.Φ h) I) = g (evalAt a₀ (coordinateValuation hj (S.Φ h) I))
  have key := DeckTransformationExistence.evalAt_map (g : P →+* P) hg ha (hasBoundedCoeffs_vectorCoeff S hj h I)
  rw [map_vectorCoeff_of_invariant S hj g hg hfix] at key
  exact key

lemma card_block_smul {a₀ : Fin j → P} (ha : IsInDomain a₀) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    blockBound S hj (fun i => g (a₀ i)) (fun s => g (c s)) h = blockBound S hj a₀ c h := by
  unfold blockBound
  simp only [fiber_smul S hj g hg hfix ha]
  have hsum : ∑ s, g (c s) • map (g : P →+* P) (fiberAt hj a₀ (S.Φ (h s))) =
      map (g : P →+* P) (∑ s, c s • fiberAt hj a₀ (S.Φ (h s))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ext I
    simp [coeff_map, map_mul]
  rw [hsum, DeckTransformationExistence.supNorm_map (g : P →+* P) hg]

theorem sameBlock_smul {a' : Fin j → P} (hsb : IsInSameBlock S hj 0 a') :
    IsInSameBlock S hj 0 fun i => g (a' i) := by
  have h0 : IsInDomain (0 : Fin j → P) := fun m => by simp
  have ha' : IsInDomain a' := hsb.1.2.1
  have hga : IsInDomain fun i => g (a' i) := fun m => by rw [hg]; exact ha' m
  have hβ : ∀ m, map (g : P →+* P) (beta S hj m) = beta S hj m := fun m =>
    map_vectorCoeff_of_invariant S hj g hg hfix _ 0
  have hβb : ∀ m, IsBounded (beta S hj m) := fun m => hasBoundedCoeffs_vectorCoeff S hj _ 0
  refine ⟨⟨h0, hga, fun m => ?_⟩, fun r c h => ?_⟩
  · have e1 := DeckTransformationExistence.evalAt_map (g : P →+* P) hg ha' (hβb m)
    have e0 := DeckTransformationExistence.evalAt_map (g : P →+* P) hg h0 (hβb m)
    rw [hβ] at e1 e0
    simp only [Pi.zero_apply, map_zero] at e0
    calc evalAt 0 (beta S hj m) = g (evalAt 0 (beta S hj m)) := e0
      _ = g (evalAt a' (beta S hj m)) := by rw [hsb.1.2.2 m]
      _ = evalAt (fun i => g (a' i)) (beta S hj m) := e1.symm
  · have e1 := card_block_smul S hj g hg hfix ha' (fun s => g.symm (c s)) h
    have e0 := card_block_smul S hj g hg hfix h0 (fun s => g.symm (c s)) h
    simp only [RingEquiv.apply_symm_apply, Pi.zero_apply, map_zero] at e1 e0
    rw [e1, ← hsb.2 r _ h]
    exact e0

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
