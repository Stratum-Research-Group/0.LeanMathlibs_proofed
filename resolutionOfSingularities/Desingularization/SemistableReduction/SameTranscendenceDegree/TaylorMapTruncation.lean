import Desingularization.SemistableReduction.SameTranscendenceDegree.ExtendedRootEquation
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace TaylorExpansion
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} {i : S.CoordinateIndex}
  {w₀ θ₀ U' : Ω}

namespace TaylorHypotheses
variable (h : TaylorHypotheses S θ G i w₀ θ₀ U')
include h

theorem approxByTruncation_localRing (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (g : S.R) (N : ℕ) :
    ApproxByTruncation N (uPrimeElem S i θ w₀ θ₀ U') (⟨g, h.localRing_le_extendedSubalgebra g.2⟩ : extendedSubalgebra S i θ w₀ θ₀ U') (mapToExtended S i θ w₀ θ₀ U' (h.taylorMapCoeffs hw g)) := by
  have hg : (g : Ω) ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range S.coordinates))) := by
    rw [← h.std.2.2.2.2]; exact g.2
  obtain ⟨H1, H2, h2, hx⟩ := exists_mul_evalPoint_eq S.coordinates θ hg
  have hsp := congrArg (mapToExtended S i θ w₀ θ₀ U') (h.taylorMapCoeffs_mul_evalPoint_eq hw g h2 hx)
  rw [map_mul, mapToExtended_evalPoint, mapToExtended_evalPoint] at hsp
  have hC1 := approxByTruncation_evalPoint (k := k) h.coordInExtended _ (h.approxByTruncation_coordInExtended N) (h.approxByTruncation_θElem hw N) H1
  have hC2 := approxByTruncation_evalPoint (k := k) h.coordInExtended _ (h.approxByTruncation_coordInExtended N) (h.approxByTruncation_θElem hw N) H2
  have hy : IsUnit (evalPoint h.coordInExtended (θElem S i θ w₀ θ₀ U') H2) := centerSubalgebra_isUnit_of_valuation_eq_one _ (by rw [h.coe_evalPoint_coordInExtended]; exact h2)
  obtain ⟨y', hy'⟩ := hy.exists_right_inv
  have hFu : IsUnit (evalPoint (fun j => mapToExtended S i θ w₀ θ₀ U' (coordSeries S i w₀ θ₀ j)) (mapToExtended S i θ w₀ θ₀ U' (h.rootSeries hw)) H2) := by
    rw [← mapToExtended_evalPoint]; exact ((h.evalLiftCondition hw).unit H2 h2).map _
  obtain ⟨F', hF'⟩ := hFu.exists_right_inv
  have key := approxByTruncation_mul hC1 (approxByTruncation_inv hC2 hy' hF')
  have e1 : (⟨g, h.localRing_le_extendedSubalgebra g.2⟩ : extendedSubalgebra S i θ w₀ θ₀ U') * evalPoint h.coordInExtended (θElem S i θ w₀ θ₀ U') H2 =
      evalPoint h.coordInExtended (θElem S i θ w₀ θ₀ U') H1 :=
    Subtype.ext (by rw [Subalgebra.coe_mul, h.coe_evalPoint_coordInExtended, h.coe_evalPoint_coordInExtended]; exact hx)
  convert key using 1
  · linear_combination (-(⟨g, h.localRing_le_extendedSubalgebra g.2⟩ : extendedSubalgebra S i θ w₀ θ₀ U')) * hy' + y' * e1
  · linear_combination (-(mapToExtended S i θ w₀ θ₀ U' (h.taylorMapCoeffs hw g))) * hF' + F' * hsp

omit h in
theorem map_trunc_eval {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (N : ℕ) (u : T)
    (F : PowerSeries T) :
    f ((PowerSeries.trunc N F).eval u) = (PowerSeries.trunc N (PowerSeries.map f F)).eval (f u) := by
  rw [trunc_eval_eq_sum, trunc_eval_eq_sum, map_sum]
  simp only [map_mul, map_pow, PowerSeries.coeff_map]

omit h in
theorem coe_coeff_mapToExtended (F : PowerSeries (pointSubalgebra S i w₀ θ₀)) (n : ℕ) :
    ((PowerSeries.coeff n (mapToExtended S i θ w₀ θ₀ U' F) : extendedSubalgebra S i θ w₀ θ₀ U') : Ω) =
      ((PowerSeries.coeff n F : pointSubalgebra S i w₀ θ₀) : Ω) := by
  rw [mapToExtended, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  exact Subalgebra.coe_inclusion pointSubalgebra_le_extendedSubalgebra _

theorem taylorMap_eq_map_mapToExtended (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (g : S.R) :
    h.taylorMap hw g = PowerSeries.map ((extendedSubalgebra S i θ w₀ θ₀ U').val : extendedSubalgebra S i θ w₀ θ₀ U' →+* Ω)
      (mapToExtended S i θ w₀ θ₀ U' (h.taylorMapCoeffs hw g)) := by
  ext n
  rw [PowerSeries.coeff_map, h.coeff_taylorMap]
  exact (coe_coeff_mapToExtended (θ := θ) (U' := U') _ n).symm

theorem exists_eq_trunc_taylorMap_add_pow_mul (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (g : S.R) (N : ℕ) : ∃ r ∈ extendedSubalgebra S i θ w₀ θ₀ U',
    (g : Ω) = (PowerSeries.trunc N (h.taylorMap hw g)).eval U' + U' ^ N * r := by
  obtain ⟨r, hr⟩ := h.approxByTruncation_localRing hw g N
  refine ⟨r, r.2, ?_⟩
  have := congrArg ((extendedSubalgebra S i θ w₀ θ₀ U').val : extendedSubalgebra S i θ w₀ θ₀ U' →+* Ω) hr
  rw [map_add, map_mul, map_pow, map_trunc_eval, ← h.taylorMap_eq_map_mapToExtended hw] at this
  exact this

theorem exists_root_sub_updatedRoot_eq_mul (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ∃ r ∈ extendedSubalgebra S i θ w₀ θ₀ U', θ - θ₀ = (S.coordinates i - w₀) * r := by
  have hJ := evalPoint_sub_evalPoint_mem (k := k) (Ideal.span {h.coordInExtended i - wZeroElem S i θ w₀ θ₀ U'}) (a := h.coordInExtended)
    (a' := updatedCoordinateElem S i θ w₀ θ₀ U') (x := θZeroElem S i θ w₀ θ₀ U') (x' := θZeroElem S i θ w₀ θ₀ U') ?_
    (by rw [sub_self]; exact zero_mem _) G
  · have h00 : evalPoint (updatedCoordinateElem S i θ w₀ θ₀ U') (θZeroElem S i θ w₀ θ₀ U') G = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero, ← h.evalPoint_updateCoord_eq_zero]
      exact (evalPoint_eq_coe_evalPoint_subalgebra (extendedSubalgebra S i θ w₀ θ₀ U') updateCoord_mem_extendedSubalgebra updatedRoot_mem_extendedSubalgebra G).symm
    rw [h00, sub_zero] at hJ
    obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.1 hJ
    obtain ⟨q, hq⟩ := Polynomial.binomExpansion (G.map (MvPolynomial.aeval (R := k) h.coordInExtended).toRingHom)
      (θZeroElem S i θ w₀ θ₀ U') (θElem S i θ w₀ θ₀ U' - θZeroElem S i θ w₀ θ₀ U')
    rw [add_sub_cancel, h.eval_map_aeval_θElem_eq_zero, h.eval_map_aeval_coordInExtended (θZeroElem S i θ w₀ θ₀ U'), ← hE] at hq
    have hU : IsUnit ((derivative (G.map (MvPolynomial.aeval (R := k) h.coordInExtended).toRingHom)).eval
        (θZeroElem S i θ w₀ θ₀ U') + q * (θElem S i θ w₀ θ₀ U' - θZeroElem S i θ w₀ θ₀ U')) :=
      centerSubalgebra_isUnit_of_valuation_eq_one _ (h.valuation_derivative_eval_add_mul_eq_one hw _ q (by
        show w (θ₀ - θ) < 1
        rw [← Valuation.map_neg, neg_sub]; exact h.dθ))
    obtain ⟨Dinv, hDinv⟩ := hU.exists_right_inv
    have key : θElem S i θ w₀ θ₀ U' - θZeroElem S i θ w₀ θ₀ U' =
        (h.coordInExtended i - wZeroElem S i θ w₀ θ₀ U') * (-(E * Dinv)) := by
      linear_combination (-Dinv) * hq - (θElem S i θ w₀ θ₀ U' - θZeroElem S i θ w₀ θ₀ U') * hDinv
    refine ⟨((-(E * Dinv) : extendedSubalgebra S i θ w₀ θ₀ U') : Ω), SetLike.coe_mem _, ?_⟩
    have := congrArg Subtype.val key
    simpa [coordInExtended, wZeroElem, θElem, θZeroElem] using this
  · intro j
    by_cases hj : j = i
    · rw [hj, show updatedCoordinateElem S i θ w₀ θ₀ U' i = wZeroElem S i θ w₀ θ₀ U' from Subtype.ext (updateCoord_self S i w₀)]
      exact Ideal.subset_span (Set.mem_singleton _)
    · have : h.coordInExtended j - updatedCoordinateElem S i θ w₀ θ₀ U' j = 0 := Subtype.ext (by simp [coordInExtended, updatedCoordinateElem, updateCoord_of_ne S w₀ hj])
      rw [this]; exact zero_mem _

end TaylorHypotheses

end TaylorExpansion
end Desingularization.SemistableReduction.GoodCharts
