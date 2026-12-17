import Desingularization.LogResolution.ContractionFlows.NewtonStep
open MvPowerSeries Filter Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

lemma formalPartialDeriv_sub {R : Type u} [NormedField R] {j : ℕ} (m : Fin j) (F G : MvPowerSeries (Fin j) R) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (F - G) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m F - Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m G := by
  ext I
  rw [map_sub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_sub, mul_sub]

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {j : ℕ}

lemma jacobianMatrixAt_rescale_sub_C (f : Fin j → MvPowerSeries (Fin j) Q) (y : Fin j → Q) (π : Q) (a : Fin j → Q) :
    Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt (fun i => rescale π (f i - C (y i))) a =
      π • Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => π * a l) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i)) := by
  ext i m
  simp only [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [formalPartialDeriv_rescale, evalTsum_smul, evalTsum_rescale, formalPartialDeriv_sub, formalPartialDeriv_C, sub_zero]

theorem exists_evalTsum_eq_of_jacobian_hasConstantNorm (f : Fin j → MvPowerSeries (Fin j) Q) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ i I, ‖coeff I (f i)‖ ≤ B) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f)) (S : Subring Q)
    (hS : IsClosed (S : Set Q)) (hfS : ∀ i I, coeff I (f i) ∈ S)
    (hc0S : (constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f))⁻¹ ∈ S) {π : Q} (hπS : π ∈ S) (hπiS : π⁻¹ ∈ S)
    (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1) {x y : Fin j → Q} (hxS : ∀ m, x m ∈ S) (hyS : ∀ m, y m ∈ S)
    (hx : ∀ m, ‖x m‖ ≤ ‖π‖) (hy : ∀ m, ‖y m‖ ≤ B) {η : ℝ} (hη0 : 0 ≤ η)
    (hval : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (f i) - y i‖ ≤ η)
    (h1 : B ^ j / (‖π‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f)‖) * η ≤ 1)
    (h2 : B * (B ^ j / (‖π‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f)‖)) ^ 2 * η ≤ 1 / 2) :
    ∃ z : Fin j → Q, (∀ m, z m ∈ S) ∧ (∀ m, ‖z m‖ ≤ ‖π‖) ∧ (∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum z (f i) = y i) ∧
      ∀ m, ‖z m - x m‖ ≤ ‖π‖ * (B ^ j / (‖π‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f)‖) * η) := by
  classical
  set J := ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f)‖ with hJdef
  have hJ0 : 0 < J := norm_pos_iff.2 hJ.1
  have hπp : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  set F : Fin j → MvPowerSeries (Fin j) Q := fun i => rescale π (f i - C (y i)) with hF
  have hcb : ∀ i I, ‖coeff I (f i - C (y i))‖ ≤ B := by
    intro i I
    rw [map_sub]
    refine (norm_sub_le_max _ _).trans (max_le (hB i I) ?_)
    rw [coeff_C]
    split_ifs
    · exact hy i
    · rw [norm_zero]; linarith
  have hbf : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f i) := fun i => ⟨B, hB i⟩
  have hpt : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → ∀ m, ‖π * a m‖ < 1 := fun a ha m => by
    rw [norm_mul]
    exact (mul_le_of_le_one_right hπp.le (ha m)).trans_lt hπ1
  have hdet : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) →
      (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a).det = π ^ j * Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => π * a l) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) := by
    intro a ha
    rw [hF, jacobianMatrixAt_rescale_sub_C, Matrix.det_smul, Fintype.card_fin, Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian,
      evalTsum_det _ (hpt a ha) (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i)) (fun i m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hbf i) m)]
    simp only [Matrix.of_apply]
  have hNH : Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.NewtonHypotheses F B (‖π‖ ^ j * J) := by
    refine ⟨fun i => isRestricted_rescale_of_norm_lt_one hπ1 (hcb i), hB1, fun i I => norm_coeff_rescale_le hπ1.le (hcb i) I,
      by positivity, fun a ha => ?_⟩
    rw [hdet a ha, norm_mul, norm_pow, norm_evalTsum_eq_norm_constantCoeff hJ _ (hpt a ha)]
  have hFS : ∀ i I, coeff I (F i) ∈ S := by
    intro i I
    rw [hF, coeff_rescale, map_sub, coeff_C]
    refine S.mul_mem (S.sub_mem (hfS i I) ?_) (S.pow_mem hπS _)
    split_ifs
    · exact hyS i
    · exact S.zero_mem
  have hstep : ∀ a : Fin j → Q, (∀ m, ‖a m‖ ≤ 1) → (∀ m, a m ∈ (S : Set Q)) →
      ∀ m, Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.newtonStep F a m ∈ (S : Set Q) := by
    intro a ha haS m
    refine newtonStep_mem_subring S hS hNH.restr hFS a ha haS ?_ m
    have hdS : (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a).det ∈ S := det_mem_subring S _ fun i k =>
      evalTsum_mem_subring S hS (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.isRestricted_formalPartialDeriv (hNH.restr i) k)
        (fun I => by rw [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.coeff_formalPartialDeriv]; exact S.mul_mem (natCast_mem S _) (hFS i _)) a ha haS
    set e := Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => π * a l) (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) with he
    have heS : e ∈ S := by
      have : e = (π⁻¹) ^ j * (Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.jacobianMatrixAt F a).det := by
        rw [hdet a ha, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hπ0, one_pow, one_mul]
      rw [this]
      exact S.mul_mem (S.pow_mem hπiS _) hdS
    have heinv : e⁻¹ ∈ S := inv_mem_of_norm_sub_lt S hS hc0S heS (norm_evalTsum_sub_constantCoeff_lt hJ _ (hpt a ha))
    rw [hdet a ha, mul_inv, ← inv_pow]
    exact S.mul_mem (S.pow_mem hπiS _) heinv
  set a0 : Fin j → Q := fun m => π⁻¹ * x m with ha0
  have ha0n : ∀ m, ‖a0 m‖ ≤ 1 := fun m => by
    rw [ha0, norm_mul, norm_inv, inv_mul_le_one₀ hπp]
    exact hx m
  have ha0S : ∀ m, a0 m ∈ (S : Set Q) := fun m => S.mul_mem hπiS (hxS m)
  have hpa0 : (fun l => π * a0 l) = x := by
    funext l
    rw [ha0, ← mul_assoc, mul_inv_cancel₀ hπ0, one_mul]
  have hxl : ∀ m, ‖x m‖ < 1 := fun m => (hx m).trans_lt hπ1
  have hvalF : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt F a0 i‖ ≤ η := by
    intro i
    simp only [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt, hF, evalTsum_rescale, hpa0]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hxl (hbf i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
    exact hval i
  obtain ⟨b, hb1, hbS, hbv, hbd⟩ := exists_valueVectorAt_eq_zero_mem_of_isClosed hNH (S : Set Q) hS hstep a0 ha0n ha0S hη0 hvalF h1 h2
  refine ⟨fun m => π * b m, fun m => S.mul_mem hπS (hbS m), fun m => ?_, fun i => ?_, fun m => ?_⟩
  · rw [norm_mul]
    exact mul_le_of_le_one_right hπp.le (hb1 m)
  · have := congrFun hbv i
    simp only [Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.valueVectorAt, hF, evalTsum_rescale, Pi.zero_apply] at this
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub (hpt b hb1) (hbf i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, sub_eq_zero] at this
    exact this
  · have e : π * b m - x m = π * (b m - a0 m) := by
      rw [mul_sub, ha0, ← mul_assoc, mul_inv_cancel₀ hπ0, one_mul]
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_left (hbd m) hπp.le

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition
