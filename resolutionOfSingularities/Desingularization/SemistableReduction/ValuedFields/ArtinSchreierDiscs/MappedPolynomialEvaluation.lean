import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ClosedSubringApproximation
open MvPowerSeries Filter Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
variable {ι : P →+* Q}

lemma norm_coeff_map (hι : ∀ x, ‖ι x‖ = ‖x‖) {σ : Type} (g : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    ‖coeff I (map ι g)‖ = ‖coeff I g‖ := by
  rw [coeff_map, hι]

lemma pderiv_map {j : ℕ} (g : MvPowerSeries (Fin j) P) (m : Fin j) : pairing m (map ι g) = map ι (pairing m g) := by
  ext I
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, coeff_map, coeff_map, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, map_mul, map_natCast]

lemma jacobian_map {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) :
    GlobalFrames.jacobian (fun m => map ι (β m)) = map ι (GlobalFrames.jacobian β) := by
  unfold GlobalFrames.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [pderiv_map]

lemma map_const (hι : ∀ x, ‖ι x‖ = ‖x‖) {j : ℕ} {β : Fin j → MvPowerSeries (Fin j) P}
    (h : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian β)) : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian fun m => map ι (β m)) := by
  rw [jacobian_map]
  refine ⟨?_, fun I => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero ι).2 h.1
  · rw [norm_coeff_map hι, ← coeff_zero_eq_constantCoeff_apply, coeff_map, hι,
      coeff_zero_eq_constantCoeff_apply]
    exact h.2 I

lemma isClosed_range [CompleteSpace P] (hι : ∀ x, ‖ι x‖ = ‖x‖) : IsClosed (ι.range : Set Q) := by
  have hiso : Isometry ι := AddMonoidHomClass.isometry_of_norm ι hι
  exact (hiso.antilipschitz.isComplete_range hiso.uniformContinuous).isClosed

lemma lipschitzWith_eval [CompleteSpace Q] {j : ℕ} {g : MvPowerSeries (Fin j) Q} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ I, ‖coeff I g‖ ≤ B) {π : Q} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) {x x' : Fin j → Q}
    (hx : ∀ m, ‖x m‖ ≤ ‖π‖) (hx' : ∀ m, ‖x' m‖ ≤ ‖π‖) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ m, ‖x m - x' m‖ ≤ δ) : ‖evalAt x g - evalAt x' g‖ ≤ B * (δ / ‖π‖) := by
  have hπp : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  set a : Fin j → Q := fun m => π⁻¹ * x m
  set b : Fin j → Q := fun m => π⁻¹ * x' m
  have ha : ∀ m, ‖a m‖ ≤ 1 := fun m => by
    simp only [a, norm_mul, norm_inv]
    rw [inv_mul_le_one₀ hπp]
    exact hx m
  have hb : ∀ m, ‖b m‖ ≤ 1 := fun m => by
    simp only [b, norm_mul, norm_inv]
    rw [inv_mul_le_one₀ hπp]
    exact hx' m
  have hab : ∀ m, ‖a m - b m‖ ≤ δ / ‖π‖ := fun m => by
    simp only [a, b, ← mul_sub, norm_mul, norm_inv]
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hδ m) hπp.le
  have t := (EtaleNewton.taylor_expansion (isRestricted_rescale hπ1 hB) hB0 (norm_coeff_rescale_le hπ1.le hB) b a hb ha
    (div_nonneg hδ0 hπp.le) hab).1
  have ea : (fun m => π * a m) = x := by
    funext m
    simp [a, ← mul_assoc, mul_inv_cancel₀ hπ0]
  have eb : (fun m => π * b m) = x' := by
    funext m
    simp [b, ← mul_assoc, mul_inv_cancel₀ hπ0]
  rwa [evalAt_rescale, evalAt_rescale, ea, eb] at t

lemma eval_mem [CompleteSpace Q] {σ : Type} [LinearOrder σ] [Finite σ] (S : Subring Q)
    (hS : IsClosed (S : Set Q)) {g : MvPowerSeries σ Q} (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) (hgS : ∀ I, coeff I g ∈ S)
    {w : σ → Q} (hw : ∀ o, ‖w o‖ < 1) (hwS : ∀ o, w o ∈ S) : evalAt w g ∈ S := by
  have hs := (summable_eval hw hg).hasSum
  refine hS.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  refine S.sum_mem fun I _ => S.mul_mem (hgS I) ?_
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
  exact S.prod_mem fun m _ => S.pow_mem (hwS m) _

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PolynomialFactorizationApproximation
