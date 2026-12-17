import Desingularization.LogResolution.ContractionFlows.PolynomialClosure
open MvPowerSeries Filter Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
variable {ι : P →+* Q}

lemma norm_coeff_map (hι : ∀ x, ‖ι x‖ = ‖x‖) {σ : Type} (g : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    ‖coeff I (map ι g)‖ = ‖coeff I g‖ := by
  rw [coeff_map, hι]

lemma formalPartialDeriv_map {j : ℕ} (g : MvPowerSeries (Fin j) P) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (map ι g) = map ι (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m g) := by
  ext I
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_map, coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_mul, map_natCast]

lemma jacobian_map {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => map ι (β m)) = map ι (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [formalPartialDeriv_map]

lemma hasConstantNorm_jacobian_map (hι : ∀ x, ‖ι x‖ = ‖x‖) {j : ℕ} {β : Fin j → MvPowerSeries (Fin j) P}
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => map ι (β m)) := by
  rw [jacobian_map]
  refine ⟨?_, fun I => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero ι).2 h.1
  · rw [norm_coeff_map hι, ← coeff_zero_eq_constantCoeff_apply, coeff_map, hι,
      coeff_zero_eq_constantCoeff_apply]
    exact h.2 I

lemma isClosed_range_of_norm_map_eq [CompleteSpace P] (hι : ∀ x, ‖ι x‖ = ‖x‖) : IsClosed (ι.range : Set Q) := by
  have hiso : Isometry ι := AddMonoidHomClass.isometry_of_norm ι hι
  exact (hiso.antilipschitz.isComplete_range hiso.uniformContinuous).isClosed

lemma norm_evalTsum_sub_le_of_mem_polydisc [CompleteSpace Q] {j : ℕ} {g : MvPowerSeries (Fin j) Q} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ I, ‖coeff I g‖ ≤ B) {π : Q} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) {x x' : Fin j → Q}
    (hx : ∀ m, ‖x m‖ ≤ ‖π‖) (hx' : ∀ m, ‖x' m‖ ≤ ‖π‖) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ m, ‖x m - x' m‖ ≤ δ) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x g - Desingularization.NonarchimedeanAnalysis.evalTsum x' g‖ ≤ B * (δ / ‖π‖) := by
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
  have t := (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.evalTsum_taylor_bound (isRestricted_rescale_of_norm_lt_one hπ1 hB) hB0 (norm_coeff_rescale_le hπ1.le hB) b a hb ha
    (div_nonneg hδ0 hπp.le) hab).1
  have ea : (fun m => π * a m) = x := by
    funext m
    simp [a, ← mul_assoc, mul_inv_cancel₀ hπ0]
  have eb : (fun m => π * b m) = x' := by
    funext m
    simp [b, ← mul_assoc, mul_inv_cancel₀ hπ0]
  rwa [evalTsum_rescale, evalTsum_rescale, ea, eb] at t

lemma evalTsum_mem_of_isClosed_subring [CompleteSpace Q] {σ : Type} [LinearOrder σ] [Finite σ] (S : Subring Q)
    (hS : IsClosed (S : Set Q)) {g : MvPowerSeries σ Q} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hgS : ∀ I, coeff I g ∈ S)
    {w : σ → Q} (hw : ∀ o, ‖w o‖ < 1) (hwS : ∀ o, w o ∈ S) : Desingularization.NonarchimedeanAnalysis.evalTsum w g ∈ S := by
  have hs := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hw hg).hasSum
  refine hS.mem_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  refine S.sum_mem fun I _ => S.mul_mem (hgS I) ?_
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  exact S.prod_mem fun m _ => S.pow_mem (hwS m) _

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition
