import Desingularization.LogResolution.StableChartRefinement.DerivationCoeffMatrix
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem norm_derivationMatrix_sub_one_le {K E : IntermediateField k Ω} (hKE : K ≤ E)
    (C₁ C'' : ValuationChart (normValuation Ω) K) {d : C''.CoordinateIndex → Derivation k K Ω} (hd : C''.IsDualDerivations d)
    (P : K →ₐ[k] Ω) (hPE : ∀ f, P f ∈ E) (θ ε : ℝ) (hθ0 : 0 ≤ θ) (hθε : θ < ε) (hε1 : ε ≤ 1)
    (hP : ∀ f : K, ‖P f - f‖ ≤ θ * ‖(f : Ω)‖)
    (Dr : C₁.CoordinateIndex → Derivation k E Ω) (hDr : ∀ i (f : K), Dr i ⟨f, hKE f.2⟩ = d (chartIdxEquiv C₁ C'' i) f)
    (hb : ∀ i (g : E), ‖Dr i g‖ * ε ≤ ‖(g : Ω)‖) (i i' : C₁.CoordinateIndex) :
    ‖Dr i ⟨P (coordInField C'' (chartIdxEquiv C₁ C'' i')), hPE _⟩ / P (nuInField C'' (chartIdxEquiv C₁ C'' i')) -
      (1 : Matrix C₁.CoordinateIndex C₁.CoordinateIndex Ω) i i'‖ ≤ θ / ε := by
  set e := chartIdxEquiv C₁ C''
  set l := e i'
  set t : K := coordInField C'' l
  set nn : K := nuInField C'' l
  have hε0 : 0 < ε := hθ0.trans_lt hθε
  have hθ1 : θ < 1 := hθε.trans_le hε1
  have hn0 : (nn : Ω) ≠ 0 := logNormalizer_ne_zero C'' l
  have hnpos : 0 < ‖(nn : Ω)‖ := norm_pos_iff.2 hn0
  have hPn : ‖P nn‖ = ‖(nn : Ω)‖ := Desingularization.HenselianFunctions.DualNumberJacobian.norm_eq_of_norm_sub_le_mul hθ1 (hP nn)
  have hPn0 : P nn ≠ 0 := fun h => by rw [h, norm_zero] at hPn; exact hnpos.ne hPn
  have htn : ‖(t : Ω)‖ ≤ ‖(nn : Ω)‖ := by
    have := JacobianBound.nnnorm_coords_le_logNormalizer C'' l
    exact_mod_cast this
  set x : E := ⟨P t, hPE t⟩ - ⟨t, hKE t.2⟩ with hxdef
  have hx : ‖(x : Ω)‖ ≤ θ * ‖(nn : Ω)‖ := (hP t).trans (mul_le_mul_of_nonneg_left htn hθ0)
  have hsplit : Dr i ⟨P t, hPE t⟩ = d (e i) t + Dr i x := by
    rw [hxdef, map_sub, hDr]; ring
  have hdual : d (e i) t = if i = i' then (nn : Ω) else 0 := by
    rw [hd (e i) l t rfl]
    simp only [l, e.injective.eq_iff]
    rfl
  have hDx : ‖Dr i x‖ ≤ θ * ‖(nn : Ω)‖ / ε := by
    rw [le_div_iff₀ hε0]; exact (hb i x).trans hx
  have key : Dr i ⟨P t, hPE t⟩ / P nn - (1 : Matrix C₁.CoordinateIndex C₁.CoordinateIndex Ω) i i' =
      (Dr i x + if i = i' then (nn : Ω) - P nn else 0) / P nn := by
    rw [hsplit, hdual, Matrix.one_apply]
    split_ifs <;> field_simp <;> ring
  rw [key, norm_div, hPn, div_le_div_iff₀ hnpos hε0]
  have hnum : ‖Dr i x + (if i = i' then (nn : Ω) - P nn else 0)‖ ≤ θ * ‖(nn : Ω)‖ / ε := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hDx ?_)
    split_ifs
    · rw [← norm_neg, neg_sub]
      refine (hP nn).trans ?_
      rw [le_div_iff₀ hε0]
      nlinarith [norm_nonneg (nn : Ω), mul_nonneg hθ0 (norm_nonneg (nn : Ω))]
    · rw [norm_zero]; positivity
  calc ‖Dr i x + (if i = i' then (nn : Ω) - P nn else 0)‖ * ε ≤ θ * ‖(nn : Ω)‖ / ε * ε :=
        mul_le_mul_of_nonneg_right hnum hε0.le
    _ = θ * ‖(nn : Ω)‖ := by field_simp

end Desingularization.LogResolution.PushedBall.DerivationExtension
