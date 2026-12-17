import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GaussPointFiniteness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FiniteClopenCondition
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberFiniteness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] {σ : Type} [Finite σ] [LinearOrder σ]

lemma monomial_map (i : P →+* Q) (a : σ → P) (I : σ →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (fun m => i (a m)) I = i (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial a I) := by
  simp [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]

lemma evalAt_map (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {a : σ → P} (ha : ∀ m, ‖a m‖ < 1)
    {f : MvPowerSeries σ P} (hf : IsBounded f) :
    evalAt (fun m => i (a m)) (map i f) = i (evalAt a f) := by
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  have h := ((summable_eval ha hf).hasSum).map i.toAddMonoidHom hc
  rw [eval_eq_tsum, eval_eq_tsum]
  refine Eq.trans ?_ h.tsum_eq
  congr 1
  funext I
  simp [coeff_map, monomial_map]

end

lemma evalAt_zero_point {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) :
    evalAt (0 : σ → P) f = constantCoeff f := by
  rw [eval_eq_tsum, tsum_eq_single 0]
  · simp [monomial_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have hz : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial (0 : σ → P) I = 0 := by
      unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [hz, mul_zero]

lemma linearPart_eq_jacobian {j : ℕ} {P : Type u} [NormedField P] (f : Fin j → series j P) :
    linearPart f = constantCoeff (jacobian f) := by
  unfold linearPart jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv]
  simp

lemma linearPart_map {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (f : Fin j → series j P) : linearPart (fun m => map i (f m)) = i (linearPart f) := by
  unfold linearPart
  rw [RingHom.map_det]
  congr 1

section
variable {E Q : Type u} [NormedField E] [NormedField Q] [IsUltrametricDist Q]

lemma bijective_of_close {φ ξ : E →+* Q} (hξ : ∀ x, ‖ξ x‖ = ‖x‖) {c : ℝ} (hc : c < 1)
    (h : ∀ x, ‖φ x - ξ x‖ ≤ c * ‖x‖) (x : E) : ‖φ x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hlt : ‖φ x - ξ x‖ < ‖ξ x‖ := by
    rw [hξ]
    exact (h x).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 hx) hc)
  have hs : φ x = ξ x + (φ x - ξ x) := by ring
  rw [hs, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hξ]

lemma eq_of_close_pow {p : ℕ} [Fact p.Prime] [CharP Q p] {φ ξ : E →+* Q} {c : ℝ} (hc0 : 0 ≤ c)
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

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberFiniteness
