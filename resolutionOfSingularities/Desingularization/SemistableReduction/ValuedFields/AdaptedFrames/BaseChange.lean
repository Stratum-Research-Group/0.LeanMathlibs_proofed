import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ScalarAction
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MaximalIdealDecomposition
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

def toModule (hM : S'.M = S.M) (h : S.M) : S'.M := ⟨h.1, by rw [hM]; exact h.2⟩

def fromModule (hM : S'.M = S.M) (h : S'.M) : S.M := ⟨h.1, by rw [← hM]; exact h.2⟩

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma toModel_fromModel (h : S'.M) : toModule hM (fromModule hM h) = h := Subtype.ext rfl

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma lift_map (f : series j P) : chartLift hj (map i f) = map i (chartLift hj f) := by
  ext I; rw [coeff_lift, coeff_map, coeff_map, coeff_lift]; split_ifs <;> simp

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma valuationCoeff_map (F : series n P) (I : valuationVector n j →₀ ℕ) : coordinateValuation hj (map i F) I = map i (coordinateValuation hj F I) := by
  ext J; rw [coeff_coeffSeq, coeff_map, coeff_map, coeff_coeffSeq]

include hΦ in
omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma comparisonMap_baseChange (m : Fin j) : beta S' hj m = map i (beta S hj m) := by
  unfold beta; rw [hΦ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl, valuationCoeff_map]

include hΦ in
omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma elements_baseChange {r : ℕ} (c : Fin r → series j P) (h : Fin r → S.M) :
    Element S' hj (fun l => map i (c l)) (fun l => toModule hM (h l)) = map i (Element S hj c h) := by
  unfold Element; rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, lift_map, hΦ (h l) _ rfl]

include hi in
lemma fiberAt_map {x : Fin j → P} (hx : IsInDomain x) {F : series n P} (hF : IsBounded F) :
    fiberAt hj (fun m => i (x m)) (map i F) = map i (fiberAt hj x F) := by
  ext I
  rw [coeff_fiberAt, coeff_map, coeff_fiberAt, valuationCoeff_map, evalAt_map i hi hx (hasBoundedCoeffs_coeffSeq hj hF I)]

include hi hΦ in
lemma blockNorm_baseChange {x : Fin j → P} (hx : IsInDomain x) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    blockBound S' hj (fun m => i (x m)) (fun s => i (c s)) (fun s => toModule hM (h s)) = blockBound S hj x c h := by
  unfold blockBound
  have e : (∑ s, i (c s) • fiberAt hj (fun m => i (x m)) (S'.Φ (toModule hM (h s)))) =
      map i (∑ s, c s • fiberAt hj x (S.Φ (h s))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [hΦ (h s) _ rfl, fiberAt_map hi hx (hasBoundedCoeffs_Phi S _)]
    ext I; simp [coeff_map]
  rw [e, supNorm_map i hi]

include hi hM hΦ in
lemma sameFiber_descend {x y : Fin j → P}
    (h : IsInSameBlock S' hj (fun m => i (x m)) (fun m => i (y m))) : IsInSameBlock S hj x y := by
  obtain ⟨⟨hx', hy', hp⟩, hb⟩ := h
  have hx : IsInDomain x := fun m => by have := hx' m; rwa [hi] at this
  have hy : IsInDomain y := fun m => by have := hy' m; rwa [hi] at this
  refine ⟨⟨hx, hy, fun m => ?_⟩, fun r c h => ?_⟩
  · have := hp m
    rw [comparisonMap_baseChange hΦ, evalAt_map i hi hx (hasBoundedCoeffs_comparisonMap m), evalAt_map i hi hy (hasBoundedCoeffs_comparisonMap m)] at this
    exact i.injective this
  · rw [← blockNorm_baseChange hi hM hΦ hx c h, ← blockNorm_baseChange hi hM hΦ hy c h]; exact hb r _ _

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence
