import Desingularization.SemistableReduction.TaylorPolydiscs.GraphPointWitnessDefs
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparableLocus
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FiniteFibers
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] {σ : Type} [Finite σ] [LinearOrder σ]

lemma evalMonomial_map (i : P →+* Q) (a : σ → P) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => i (a m)) I = i (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma evalAt_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {a : σ → P} (ha : ∀ m, ‖a m‖ < 1)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (a m)) (map i f) = i (Desingularization.NonarchimedeanAnalysis.evalTsum a f) := by
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha hf).hasSum).map i.toAddMonoidHom hc
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Eq.trans ?_ h.tsum_eq
  congr 1
  funext I
  simp [coeff_map, evalMonomial_map]

end

lemma evalAt_zero {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : σ → P) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [this, mul_zero]

lemma jacobianAtOrigin_eq_constantCoeff_jacobian {j : ℕ} {P : Type u} [NormedField P] (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    jacobianAtOrigin f = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) := by
  unfold jacobianAtOrigin Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma jacobianAtOrigin_map {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : jacobianAtOrigin (fun m => map i (f m)) = i (jacobianAtOrigin f) := by
  unfold jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1

section
variable {E Q : Type u} [NormedField E] [NormedField Q] [IsUltrametricDist Q]

lemma norm_apply_eq_of_close_isometry {φ ξ : E →+* Q} (hξ : ∀ x, ‖ξ x‖ = ‖x‖) {c : ℝ} (hc : c < 1)
    (h : ∀ x, ‖φ x - ξ x‖ ≤ c * ‖x‖) (x : E) : ‖φ x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hlt : ‖φ x - ξ x‖ < ‖ξ x‖ := by
    rw [hξ]
    exact (h x).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 hx) hc)
  have : φ x = ξ x + (φ x - ξ x) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hξ]

lemma apply_eq_of_close_of_forall_exists_pow_eq {p : ℕ} [Fact p.Prime] [CharP Q p] {φ ξ : E →+* Q} {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c < 1) (h : ∀ x, ‖φ x - ξ x‖ ≤ c * ‖x‖) {x : E} (hx : ∀ N : ℕ, ∃ y : E, y ^ p ^ N = x) :
    φ x = ξ x := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have hb : ∀ N : ℕ, ‖φ x - ξ x‖ ≤ ‖x‖ * c ^ N := by
    intro N
    obtain ⟨y, rfl⟩ := hx N
    rw [map_pow, map_pow, ← sub_pow_char_pow, norm_pow, norm_pow]
    calc ‖φ y - ξ y‖ ^ p ^ N ≤ (c * ‖y‖) ^ p ^ N := pow_le_pow_left₀ (norm_nonneg _) (h y) _
      _ = ‖y‖ ^ p ^ N * c ^ p ^ N := by ring
      _ ≤ ‖y‖ ^ p ^ N * c ^ N := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_of_le_one hc0 hc.le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have ht : Filter.Tendsto (fun N : ℕ => ‖x‖ * c ^ N) Filter.atTop (nhds (‖x‖ * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).const_mul _
  rw [mul_zero] at ht
  exact ge_of_tendsto' ht hb

end

end Desingularization.SemistableReduction.UniversalPolydiscs.FiniteFibers
