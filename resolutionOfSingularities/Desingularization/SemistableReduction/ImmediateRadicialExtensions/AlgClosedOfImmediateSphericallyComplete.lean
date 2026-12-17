import Desingularization.SemistableReduction.ImmediateRadicialExtensions.RootApproximation
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open Polynomial

theorem isAlgClosed_of_isImmediate_of_sphericallyComplete {p : ℕ} (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) {C M : Type u} [NormedField C] [NormedField M]
    [IsUltrametricDist M] [NormedAlgebra C M] (hC : IsCompleteAlgClosedBase p C) (hsph : Desingularization.AbsorbingWords.SphericallyComplete M)
    (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - algebraMap C M c‖ < ‖x‖) : IsAlgClosed M := by
  have := hC.um
  have := hC.ac
  obtain ⟨S, _, _, _, _, f, hf⟩ := hAmb M
  refine IsAlgClosed.of_exists_root M fun P hmon hirr => ?_
  have hdeg : P.degree ≠ 0 := by
    have := hirr.natDegree_pos
    intro h
    rw [natDegree_eq_of_degree_eq_some h] at this
    exact lt_irrefl 0 this
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_eval₂_eq_zero f P hdeg
  obtain ⟨c₀, hc₀⟩ := Desingularization.AbsorbingWords.HahnSeriesApproximation.exists_forall_norm_sub_le_of_sphericallyComplete hsph f hf y
  by_cases hyc : y = f c₀
  · refine ⟨c₀, f.injective ?_⟩
    rw [← eval₂_at_apply, ← hyc, hy, map_zero]
  exfalso
  have hd : 0 < ‖y - f c₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
  obtain ⟨t, ht⟩ := hC.onto _ hd.le
  set T := f (algebraMap C M t)
  have hT : ‖T‖ = ‖y - f c₀‖ := by simp [T, hf, norm_algebraMap', ht]
  have hT0 : T ≠ 0 := norm_pos_iff.1 (hT ▸ hd)
  have ht0 : algebraMap C M t ≠ 0 := fun h => hT0 (by simp [T, h])
  set u := (y - f c₀) / T
  have hu : ‖u‖ = 1 := by rw [norm_div, hT, div_self hd.ne']
  have huT : T * u = y - f c₀ := mul_div_cancel₀ _ hT0
  set Q := P.comp (Polynomial.C c₀ + Polynomial.C (algebraMap C M t) * X)
  have hQ0 : Q.eval₂ f u = 0 := by
    rw [eval₂_comp]
    have : (Polynomial.C c₀ + Polynomial.C (algebraMap C M t) * X).eval₂ f u = y := by
      simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
      change f c₀ + T * u = y
      rw [huT]; ring
    rw [this, hy]
  have hQne : Q ≠ 0 := by
    intro h0
    rcases comp_eq_zero_iff.1 h0 with h | ⟨-, h⟩
    · exact hmon.ne_zero h
    · have := congrArg (fun q => q.coeff 1) h
      simp at this
      exact ht0 (by rw [this, map_zero])
  obtain ⟨r, hr⟩ := exists_norm_sub_lt_one_of_eval₂_eq_zero himm f hf hu.le Q hQne hQ0
  have e : y - f (c₀ + algebraMap C M t * algebraMap C M r) = T * (u - f (algebraMap C M r)) := by
    simp only [map_add, map_mul]
    change y - (f c₀ + T * f (algebraMap C M r)) = T * (u - f (algebraMap C M r))
    rw [mul_sub, huT]; ring
  have := hc₀ (c₀ + algebraMap C M t * algebraMap C M r)
  rw [e, norm_mul, hT] at this
  have h2 : ‖y - f c₀‖ * ‖u - f (algebraMap C M r)‖ < ‖y - f c₀‖ := mul_lt_of_lt_one_right hd hr
  linarith

end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
