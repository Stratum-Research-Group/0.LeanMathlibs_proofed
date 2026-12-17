import Desingularization.SemistableReduction.LevelSubgroups.FinitenessOfBoundedDecks
import Desingularization.SemistableReduction.LevelSubgroups.AffineApproximation
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : PowerSeriesModel p ι t j} {S' : PowerSeriesModel p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))

def modelCast (hM : S'.M = S.M) (h : S.M) : S'.M := ⟨h.1, by rw [hM]; exact h.2⟩

def modelCastSymm (hM : S'.M = S.M) (h : S'.M) : S.M := ⟨h.1, by rw [← hM]; exact h.2⟩

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma modelCast_modelCastSymm (h : S'.M) : modelCast hM (modelCastSymm hM h) = h := Subtype.ext rfl

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma extendVars_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : extendVars hj (map i f) = map i (extendVars hj f) := by
  ext I; rw [coeff_extendVars, coeff_map, coeff_map, coeff_extendVars]; split_ifs <;> simp

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma fiberCoeff_map (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : frameCoeff hj (map i F) I = map i (frameCoeff hj F I) := by
  ext J; rw [coeff_fiberCoeff_eq_coeff_add, coeff_map, coeff_map, coeff_fiberCoeff_eq_coeff_add]

include hΦ in
omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma baseMap_baseChange (m : Fin j) : baseMap S' hj m = map i (baseMap S hj m) := by
  unfold baseMap; rw [hΦ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl, fiberCoeff_map]

include hΦ in
omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma extendedCombination_baseChange {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) :
    extendedCombination S' hj (fun l => map i (c l)) (fun l => modelCast hM (h l)) = map i (extendedCombination S hj c h) := by
  unfold extendedCombination; rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, extendVars_map, hΦ (h l) _ rfl]

include hi in
lemma fiberAt_map {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    restrictFiberAt hj (fun m => i (x m)) (map i F) = map i (restrictFiberAt hj x F) := by
  ext I
  rw [coeff_fiberAt_eq_evalTsum_fiberCoeff, coeff_map, coeff_fiberAt_eq_evalTsum_fiberCoeff, fiberCoeff_map, eval_map i hi hx (hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj hF I)]

include hi hΦ in
lemma fiberNorm_baseChange {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    fiberCombinationSupNorm S' hj (fun m => i (x m)) (fun s => i (c s)) (fun s => modelCast hM (h s)) = fiberCombinationSupNorm S hj x c h := by
  unfold fiberCombinationSupNorm
  have e : (∑ s, i (c s) • restrictFiberAt hj (fun m => i (x m)) (S'.Φ (modelCast hM (h s)))) =
      map i (∑ s, c s • restrictFiberAt hj x (S.Φ (h s))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [hΦ (h s) _ rfl, fiberAt_map hi hx (isBounded_embedding S _)]
    ext I; simp [coeff_map]
  rw [e, supNorm_map i hi]

include hi hM hΦ in
lemma sameFiberNorm_of_sameFiberNorm_baseChange {x y : Fin j → P}
    (h : HasSameFiberSupNorms S' hj (fun m => i (x m)) (fun m => i (y m))) : HasSameFiberSupNorms S hj x y := by
  obtain ⟨⟨hx', hy', hp⟩, hb⟩ := h
  have hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun m => by have := hx' m; rwa [hi] at this
  have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun m => by have := hy' m; rwa [hi] at this
  refine ⟨⟨hx, hy, fun m => ?_⟩, fun r c h => ?_⟩
  · have := hp m
    rw [baseMap_baseChange hΦ, eval_map i hi hx (isBounded_baseMap m), eval_map i hi hy (isBounded_baseMap m)] at this
    exact i.injective this
  · rw [← fiberNorm_baseChange hi hM hΦ hx c h, ← fiberNorm_baseChange hi hM hΦ hy c h]; exact hb r _ _

end
end Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame
