import Desingularization.SemistableReduction.TaylorPolydiscs.GraphPointWitnessDefs
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Filter

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TransitionBound

section
variable {j : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {A : Type u} [CommRing A]

lemma coeff_map_mul_prod_pow (ψ : A →+* H) (y : Fin j → A) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j A) (I : Fin j →₀ ℕ) :
    coeff I (map ψ F) * I.prod (fun m e => ψ (y m) ^ e) =
      ψ (coeff I F * I.prod (fun m e => y m ^ e)) := by
  simp [coeff_map, map_mul, map_finsuppProd, map_pow]

lemma finite_setOf_le_norm_of_tendsto {t : (Fin j →₀ ℕ) → H} (h : Tendsto t cofinite (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    {I | ε ≤ ‖t I‖}.Finite := by
  rw [Metric.tendsto_nhds] at h
  have hev := h ε hε
  rw [eventually_cofinite] at hev
  simpa [dist_zero_right, not_lt] using hev

theorem evalAt_map_eq_of_isometric (i φ : A →+* H) (hφ : ∀ a, ‖φ a‖ = ‖i a‖) (y : Fin j → A) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j A)
    (s : A) (hs : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (y m)) (map i F) = i s) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => φ (y m)) (map φ F) = φ s := by
  set t : (Fin j →₀ ℕ) → A := fun I => coeff I F * I.prod (fun m e => y m ^ e) with ht
  have hi : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (y m)) (map i F) = ∑' I, i (t I) := by
    unfold Desingularization.NonarchimedeanAnalysis.evalTsum; exact tsum_congr fun I => coeff_map_mul_prod_pow i y F I
  have hφ' : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => φ (y m)) (map φ F) = ∑' I, φ (t I) := by
    unfold Desingularization.NonarchimedeanAnalysis.evalTsum; exact tsum_congr fun I => coeff_map_mul_prod_pow φ y F I
  rw [hφ']; rw [hi] at hs
  by_cases hsum : Summable (fun I => i (t I))
  · have h1 : HasSum (fun I => i (t I)) (i s) := hs ▸ hsum.hasSum
    have h2 : HasSum (fun I => φ (t I)) (φ s) := by
      unfold HasSum at h1 ⊢
      rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
      refine h1.congr fun S => ?_
      have e1 : ∑ b ∈ S, φ (t b) - φ s = φ (∑ b ∈ S, t b - s) := by simp [map_sub, map_sum]
      have e2 : ∑ b ∈ S, i (t b) - i s = i (∑ b ∈ S, t b - s) := by simp [map_sub, map_sum]
      simp only [e1, e2, hφ]
    exact h2.tsum_eq
  · have hs0 : φ s = 0 := by
      rw [tsum_eq_zero_of_not_summable hsum] at hs
      rw [← norm_eq_zero, hφ, ← hs, norm_zero]
    rw [hs0]
    apply tsum_eq_zero_of_not_summable
    intro hφs
    apply hsum
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm
    intro ε hε
    have hfin := finite_setOf_le_norm_of_tendsto hφs.tendsto_cofinite_zero ε hε
    simpa [hφ] using hfin

end

section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma matrix_map_inv {K L : Type*} [Field K] [Field L] (f : K →+* L) (A : Matrix n n K) :
    (A.map f)⁻¹ = A⁻¹.map f := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have h1 : (A.map f).det = f A.det := (RingHom.map_det f A).symm
  have h2 : (A.map f).adjugate = A.adjugate.map f := (RingHom.map_adjugate f A).symm
  rw [h1, h2]
  ext a b
  simp [Ring.inverse_eq_inv', map_inv₀]

lemma norm_mul_apply_le_mul {H : Type*} [NormedField H] [IsUltrametricDist H] (X Y : Matrix n n H)
    {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hX : ∀ a b, ‖X a b‖ ≤ c) (hY : ∀ a b, ‖Y a b‖ ≤ c') (a b : n) :
    ‖(X * Y) a b‖ ≤ c * c' := by
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hc')
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hX a k) (hY k b) (norm_nonneg _) hc

end

end Desingularization.SemistableReduction.UniversalPolydiscs.TransitionBound
