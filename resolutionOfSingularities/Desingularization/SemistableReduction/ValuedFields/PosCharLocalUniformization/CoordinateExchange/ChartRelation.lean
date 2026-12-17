import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.ExchangeData
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

noncomputable def chartValuationMap {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) : Option S.Index → MvPolynomial (Fin 3) Ω :=
  fun o => Option.elim o (MvPolynomial.X 2) (fun j => if j = i then MvPolynomial.X 0 else MvPolynomial.C (S.parameter j))

theorem eval_algHom_apply {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (y : Fin 3 → Ω) :
    (fun o => MvPolynomial.eval y (chartValuationMap S i o)) = fun o => Option.elim o (y 2) (Function.update S.parameter i (y 0)) := by
  classical
  funext o
  rcases o with _ | j
  · simp [chartValuationMap]
  · by_cases hj : j = i
    · subst hj; simp [chartValuationMap]
    · simp [chartValuationMap, hj, Function.update_of_ne hj]

theorem eval_sub_algHom_apply {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (y : Fin 3 → Ω)
    (H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) :
    MvPolynomial.eval y (chartSubring (R := valuationRing k w) (chartValuationMap S i) (MvPolynomial.X 1) H) =
      (specialization H (fun o => Option.elim o (y 2) (Function.update S.parameter i (y 0)))).eval (y 1) := by
  rw [eval_sub_eq, eval_algHom_apply, MvPolynomial.eval_X]; rfl

theorem update_eq {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) (y0 y2 : Ω) (h : y2 = centerCoordinateAt S i y0) :
    (fun o => Option.elim o y2 (Function.update S.parameter i y0)) = Desingularization.SemistableReduction.RegularModels.ChartExpansion.update S i y0 := by
  subst h; rfl

theorem translate_X_eq {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) :
    (fun o => Option.elim o S.x0 (Function.update S.parameter i (S.parameter i))) = translatedCoordinate S := by
  funext o; rcases o with _ | j
  · rfl
  · simp [translatedCoordinate]

noncomputable def chartRelation (b0 b2 s0 s2 : Ω) : Fin 3 → MvPolynomial (Fin 3) Ω :=
  ![MvPolynomial.C b0 + MvPolynomial.C s0 * MvPolynomial.X 0, MvPolynomial.X 1,
    MvPolynomial.C b2 + MvPolynomial.C s2 * MvPolynomial.X 2]

theorem eval_relation (b0 b2 s0 s2 : Ω) (y : Fin 3 → Ω) :
    (fun n => MvPolynomial.eval y (chartRelation b0 b2 s0 s2 n)) = ![b0 + s0 * y 0, y 1, b2 + s2 * y 2] := by
  funext n; fin_cases n <;> simp [chartRelation]

theorem relation_mem {b0 b2 s0 s2 : Ω} (h0 : w b0 ≤ 1) (h2 : w b2 ≤ 1) (hs0 : w s0 ≤ 1) (hs2 : w s2 ≤ 1) (n : Fin 3) :
    chartRelation b0 b2 s0 s2 n ∈ chartResidueMap (Fin 3) w.integer := by
  fin_cases n
  · exact add_mem (integral_C ((Valuation.mem_integer_iff _ _).2 h0))
      (mul_mem (integral_C ((Valuation.mem_integer_iff _ _).2 hs0)) (integral_X _ _))
  · exact integral_X _ _
  · exact add_mem (integral_C ((Valuation.mem_integer_iff _ _).2 h2))
      (mul_mem (integral_C ((Valuation.mem_integer_iff _ _).2 hs2)) (integral_X _ _))

theorem relation_mem_span {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index) {b0 b2 s0 s2 : Ω} (h0 : w b0 ≤ 1)
    (h2 : w b2 ≤ 1) (hs0 : w s0 ≤ 1) (hs2 : w s2 ≤ 1) (ht : ∀ j, w (S.parameter j) ≤ 1)
    (H : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) :
    MvPolynomial.aeval (chartRelation b0 b2 s0 s2) (chartSubring (R := valuationRing k w) (chartValuationMap S i) (MvPolynomial.X 1) H) ∈ chartResidueMap (Fin 3) w.integer := by
  classical
  rw [aeval_sub_eq]
  refine sub_mem_integers (fun a => (Valuation.mem_integer_iff _ _).2 a.2) (fun o => ?_) ?_ H
  · rcases o with _ | j
    · simpa [chartValuationMap] using relation_mem h0 h2 hs0 hs2 2
    · by_cases hj : j = i
      · simpa [chartValuationMap, hj] using relation_mem h0 h2 hs0 hs2 0
      · simpa [chartValuationMap, hj] using integral_C (σ := Fin 3) ((Valuation.mem_integer_iff _ _).2 (ht j))
  · simpa using relation_mem h0 h2 hs0 hs2 1

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
