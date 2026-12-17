import Desingularization.SemistableReduction.SameTranscendenceDegree.TopDominantIndexProducts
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

theorem valuation_coeff_taylorMap_le_one (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (g : S.R) (m : ℕ) : w (PowerSeries.coeff m (h.taylorMap hw g)) ≤ 1 := by
  rw [h.coeff_taylorMap]
  exact h.valuation_le_one_of_mem_pointSubalgebra hw _ (SetLike.coe_mem _)

theorem valuation_coeff_zero_taylorMap_sub_lt_one (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (g : S.R) : w (PowerSeries.coeff 0 (h.taylorMap hw g) - g) < 1 := by
  have hg : (g : Ω) ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range S.coordinates))) := by
    rw [← h.std.2.2.2.2]; exact g.2
  obtain ⟨H1, H2, h2, hx⟩ := exists_mul_evalPoint_eq S.coordinates θ hg
  have hsp := congrArg PowerSeries.constantCoeff (h.taylorMapCoeffs_mul_evalPoint_eq hw g h2 hx)
  rw [map_mul, h.constantCoeff_evalPoint_coordSeries, h.constantCoeff_evalPoint_coordSeries] at hsp
  have hsp' := congrArg Subtype.val hsp
  rw [Subalgebra.coe_mul, coe_evalPoint_pointCoords, coe_evalPoint_pointCoords] at hsp'
  rw [h.coeff_taylorMap, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  set σ := ((PowerSeries.constantCoeff (h.taylorMapCoeffs hw g) : pointSubalgebra S i w₀ θ₀) : Ω) with hσdef
  have hσ : w σ ≤ 1 := h.valuation_le_one_of_mem_pointSubalgebra hw _ (SetLike.coe_mem _)
  have key : (σ - g) * evalPoint S.coordinates θ H2 = σ * (evalPoint S.coordinates θ H2 - evalPoint (updateCoord S i w₀) θ₀ H2) -
      (evalPoint S.coordinates θ H1 - evalPoint (updateCoord S i w₀) θ₀ H1) := by
    linear_combination hsp' - hx
  have : w ((σ - g) * evalPoint S.coordinates θ H2) < 1 := by
    rw [key]
    apply lt_of_le_of_lt (w.map_sub _ _) (max_lt _ (h.valuation_evalPoint_sub_updateCoord_lt_one hw H1))
    rw [map_mul]
    calc w σ * w (evalPoint S.coordinates θ H2 - evalPoint (updateCoord S i w₀) θ₀ H2)
        ≤ 1 * w (evalPoint S.coordinates θ H2 - evalPoint (updateCoord S i w₀) θ₀ H2) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ < 1 := by rw [one_mul]; exact h.valuation_evalPoint_sub_updateCoord_lt_one hw H2
  rwa [map_mul, h2, mul_one] at this

theorem valuation_coeff_zero_taylorMap_of_unit (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (e : S.R) (he : w (e : Ω) = 1) :
    w (PowerSeries.coeff 0 (h.taylorMap hw e)) = 1 := by
  rw [← he]
  apply w.map_eq_of_sub_lt
  rw [he]
  exact h.valuation_coeff_zero_taylorMap_sub_lt_one hw e

theorem isTopDominantIndex_taylorMap_of_unit (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {r : ℝ≥0} (hr : r < 1) (e : S.R) (he : w (e : Ω) = 1) :
    IsTopDominantIndex w r (h.taylorMap hw e) 0 1 := by
  refine ⟨by rw [pow_zero, mul_one, h.valuation_coeff_zero_taylorMap_of_unit hw e he], fun m => ?_, fun m hm => ?_⟩
  · exact mul_le_one' (h.valuation_coeff_taylorMap_le_one hw e m) (pow_le_one₀ zero_le hr.le)
  · calc w (PowerSeries.coeff m (h.taylorMap hw e)) * r ^ m ≤ 1 * r ^ m :=
          mul_le_mul_of_nonneg_right (h.valuation_coeff_taylorMap_le_one hw e m) (by positivity)
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le hr (Nat.pos_iff_ne_zero.1 hm)

theorem isTopDominantIndex_taylorMap_monomialCoordinates (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) {r : ℝ≥0} (hr : r < 1) (j : Fin S.r) (g : S.R) (hg : (g : Ω) = S.x j) :
    IsTopDominantIndex w r (h.taylorMap hw g) 0 (w (S.x j)) := by
  have hx0 : S.x j ≠ 0 := S.monomialCoordinates_ne_zero j
  have hco : ∀ m, PowerSeries.coeff m (h.taylorMap hw g) =
      ((PowerSeries.coeff m (coordSeries S i w₀ θ₀ (Sum.inl j)) : pointSubalgebra S i w₀ θ₀) : Ω) := by
    intro m; rw [h.coeff_taylorMap, h.taylorMapCoeffs_coordinates hw (Sum.inl j) g hg]
  by_cases hij : (Sum.inl j : S.CoordinateIndex) = i
  · have hti := h.ti
    rw [← hij] at hti
    have hxi : S.x j = w₀ * (1 + U') := by
      rw [show S.x j = S.coordinates (Sum.inl j) from rfl, hti]; simp only [boundaryScaleAt, Sum.elim_inl]; ring
    have hw0 : w₀ ≠ 0 := by rintro rfl; rw [zero_mul] at hxi; exact hx0 hxi
    have hwx : w (S.x j) = w w₀ := by rw [hxi, map_mul, w.map_one_add_of_lt h.U1, mul_one]
    have ha0 : ((pointCoords S i w₀ θ₀ (Sum.inl j) : pointSubalgebra S i w₀ θ₀) : Ω) = w₀ := by
      simp only [pointCoords]; rw [hij, updateCoord_self]
    have hnu : boundaryScaleAt S i w₀ = w₀ := by rw [← hij]; rfl
    rw [hwx]
    apply isTopDominantIndex_of_linear hr hw0 le_rfl
    intro m
    rw [hco]
    simp only [coordSeries, if_pos hij, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases m with _ | _ | m <;> simp [ha0, hnu]
  · have ha0 : ((pointCoords S i w₀ θ₀ (Sum.inl j) : pointSubalgebra S i w₀ θ₀) : Ω) = S.x j := by
      simp only [pointCoords]; rw [updateCoord_of_ne S w₀ hij]; rfl
    apply isTopDominantIndex_of_linear hr hx0 (c1 := 0) (by simp)
    intro m
    rw [hco]
    simp only [coordSeries, if_neg hij, add_zero, PowerSeries.coeff_C]
    rcases m with _ | _ | m <;> simp [ha0]

end TaylorHypotheses

end TaylorExpansion
end Desingularization.SemistableReduction.GoodCharts
