import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.PointCoordinatesEvaluation
open Polynomial Desingularization.SemistableReduction.LocalMonomialization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {C : MonomialChart w K} {θ : Ω} {G : (MvPolynomial C.CoordinateIndex k)[X]}
  {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P : C.R →ₐ[k] F)

theorem eq_of_coordsInChart_eq_of_near (h : C.IsStandardEtale θ G) (hP1 : ∀ f, v (P f) ≤ 1) (Q1 Q2 : C.R →ₐ[k] F)
    (h1t : ∀ i, Q1 (coordsInChart C i) = Q2 (coordsInChart C i)) (h1 : ∀ f, v (Q1 f - P f) < 1)
    (h2 : ∀ f, v (Q2 f - P f) < 1) : Q1 = Q2 := by
  have hQ1 : ∀ f, v (Q1 f) ≤ 1 := fun f => valuation_le_one_of_near v P Q1 hP1 f (h1 f).le
  have hQ2 : ∀ f, v (Q2 f) ≤ 1 := fun f => valuation_le_one_of_near v P Q2 hP1 f (h2 f).le
  have e1 : (fun i => Q1 (coordsInChart C i)) = fun i => Q2 (coordsInChart C i) := funext h1t
  have r1 := eval_map_thetaInChart_eq_zero h Q1
  have r2 := eval_map_thetaInChart_eq_zero h Q2
  rw [e1] at r1
  rw [← polynomialInChart_map] at r1 r2
  have hab : v (Q1 (thetaInChart h) - Q2 (thetaInChart h)) < 1 := by
    have e : Q1 (thetaInChart h) - Q2 (thetaInChart h) = (Q1 (thetaInChart h) - P (thetaInChart h)) - (Q2 (thetaInChart h) - P (thetaInChart h)) := by
      ring
    rw [e]
    exact lt_of_le_of_lt (v.map_sub _ _) (max_lt (h1 _) (h2 _))
  have hd : v ((derivative ((polynomialInChart C G).map (Q2 : C.R →+* F))).eval (Q2 (thetaInChart h))) = 1 := by
    rw [derivative_map]
    have e := map_eval_eq_eval_map (Q2 : C.R →+* F) (derivative (polynomialInChart C G)) (thetaInChart h)
    have e' : ((derivative (polynomialInChart C G)).map (Q2 : C.R →+* F)).eval (Q2 (thetaInChart h)) =
        Q2 ((derivative (polynomialInChart C G)).eval (thetaInChart h)) := e.symm
    rw [e']
    exact valuation_map_eq_one_of_eq_one v Q2 hQ2 _ (valuation_derivative_polynomialInChart_eval_eq_one h)
  have hq := valuation_eval_sub_eq_of_derivative_eq_one v (p := (polynomialInChart C G).map (Q2 : C.R →+* F))
    (fun i => by rw [coeff_map]; exact hQ2 _) (hQ1 _) (hQ2 _) hd hab
  rw [r1, r2, sub_zero, map_zero, eq_comm, Valuation.zero_iff, sub_eq_zero] at hq
  have hadj : Algebra.adjoin k (insert (thetaInChart h) (Set.range (coordsInChart C))) ≤ AlgHom.equalizer Q1 Q2 :=
    Algebra.adjoin_le (by
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact hq
      · exact h1t i)
  ext f
  obtain ⟨g, h', hg, hh, hh1, e⟩ := exists_mul_eq_mem_adjoin_thetaInChart h f
  have eg : Q1 g = Q2 g := hadj hg
  have eh : Q1 h' = Q2 h' := hadj hh
  have hne : Q2 h' ≠ 0 := by
    have := valuation_eq_one_of_near v P Q2 hP1 h' hh1 (h2 h')
    intro h0
    rw [h0, map_zero] at this
    exact zero_ne_one this
  have : Q1 f * Q1 h' = Q2 f * Q2 h' := by rw [← map_mul, ← map_mul, e, eg]
  rw [eh] at this
  exact mul_right_cancel₀ hne this

end Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

theorem existsUniquePointOfCoordinates_of_standardPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (_hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hS : ChartHasMonicStandardPresentation k Ω w) : ExistsUniquePointOfCoordinates k Ω w := by
  intro K C F _ _ _ v P hP T hT
  obtain ⟨hind, θ, G, h⟩ := hS K C
  have hP1 : ∀ f, v (P f) ≤ 1 := fun f => (hP f).1
  have hT' : ∀ i, v (T i - P (coordsInChart C i)) < 1 := fun i => hT i _ rfl
  obtain ⟨Θ, hΘ, hΘP⟩ := exists_root_valuation_sub_lt_one v P h hP1 T hT'
  obtain ⟨Q, hQt, hQθ⟩ := exists_algHom_coordsInChart_thetaInChart_eq v P T Θ hind h hP1 hT' hΘ hΘP
  have hT1 : ∀ i, v (T i) ≤ 1 := fun i => by
    have e : T i = P (coordsInChart C i) + (T i - P (coordsInChart C i)) := by ring
    rw [e]
    exact (v.map_add _ _).trans (max_le (hP1 _) (hT' i).le)
  have hΘ1 : v Θ ≤ 1 := by
    have e : Θ = P (thetaInChart h) + (Θ - P (thetaInChart h)) := by ring
    rw [e]
    exact (v.map_add _ _).trans (max_le (hP1 _) hΘP.le)
  have hQP := sub_lt_one_of_generators_near v P Q h hP1 (fun i => by rw [hQt]; exact ⟨hT1 i, hT' i⟩)
    (by rw [hQθ]; exact ⟨hΘ1, hΘP⟩)
  refine ⟨Q, ⟨fun i f hf => ?_, hQP⟩, ?_⟩
  · rw [show f = coordsInChart C i from Subtype.ext hf]
    exact hQt i
  · rintro Q' ⟨hQ't, hQ'P⟩
    exact eq_of_coordsInChart_eq_of_near v P h hP1 Q' Q (fun i => by rw [hQ't i _ rfl, hQt]) hQ'P hQP

end Desingularization.SemistableReduction.Charts
