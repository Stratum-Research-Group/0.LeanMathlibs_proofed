import Desingularization.LogResolution.AdditivePolynomials.DeckFiniteness
import Desingularization.LogResolution.AdditivePolynomials.LinearApproximation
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

def castModel (hM : S'.M = S.M) (h : S.M) : S'.M := ⟨h.1, by rw [hM]; exact h.2⟩

def castModelSymm (hM : S'.M = S.M) (h : S'.M) : S.M := ⟨h.1, by rw [← hM]; exact h.2⟩

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma castModel_castModelSymm (h : S'.M) : castModel hM (castModelSymm hM h) = h := Subtype.ext rfl

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma baseToAll_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (map i f) = map i (baseToAll hj f) := by
  ext I; rw [coeff_baseToAll, coeff_map, coeff_map, coeff_baseToAll]; split_ifs <;> simp

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma fiberCoeff_map (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeff hj (map i F) I = map i (fiberCoeff hj F I) := by
  ext J; rw [coeff_fiberCoeff, coeff_map, coeff_map, coeff_fiberCoeff]

include hΦ in
omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma baseMap_eq_map (m : Fin j) : baseMap S' hj m = map i (baseMap S hj m) := by
  unfold baseMap; rw [hΦ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl, fiberCoeff_map]

include hΦ in
omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma liftCombination_map {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) :
    liftCombination S' hj (fun l => map i (c l)) (fun l => castModel hM (h l)) = map i (liftCombination S hj c h) := by
  unfold liftCombination; rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, baseToAll_map, hΦ (h l) _ rfl]

include hi in
lemma fiberAt_map {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    restrictToFiberAt hj (fun m => i (x m)) (map i F) = map i (restrictToFiberAt hj x F) := by
  ext I
  rw [coeff_fiberAt, coeff_map, coeff_fiberAt, fiberCoeff_map, evalTsum_map i hi hx (hasBoundedCoeffs_fiberCoeff hj hF I)]

include hi hΦ in
lemma blockNorm_map {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    blockNorm S' hj (fun m => i (x m)) (fun s => i (c s)) (fun s => castModel hM (h s)) = blockNorm S hj x c h := by
  unfold blockNorm
  have e : (∑ s, i (c s) • restrictToFiberAt hj (fun m => i (x m)) (S'.Φ (castModel hM (h s)))) =
      map i (∑ s, c s • restrictToFiberAt hj x (S.Φ (h s))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [hΦ (h s) _ rfl, fiberAt_map hi hx (hasBoundedCoeffs_seriesMap S _)]
    ext I; simp [coeff_map]
  rw [e, supNorm_map i hi]

include hi hM hΦ in
lemma sameBlock_of_sameBlock_map {x y : Fin j → P}
    (h : SameBlock S' hj (fun m => i (x m)) (fun m => i (y m))) : SameBlock S hj x y := by
  obtain ⟨⟨hx', hy', hp⟩, hb⟩ := h
  have hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun m => by have := hx' m; rwa [hi] at this
  have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun m => by have := hy' m; rwa [hi] at this
  refine ⟨⟨hx, hy, fun m => ?_⟩, fun r c h => ?_⟩
  · have := hp m
    rw [baseMap_eq_map hΦ, evalTsum_map i hi hx (hasBoundedCoeffs_baseMap m), evalTsum_map i hi hy (hasBoundedCoeffs_baseMap m)] at this
    exact i.injective this
  · rw [← blockNorm_map hi hM hΦ hx c h, ← blockNorm_map hi hM hΦ hy c h]; exact hb r _ _

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
