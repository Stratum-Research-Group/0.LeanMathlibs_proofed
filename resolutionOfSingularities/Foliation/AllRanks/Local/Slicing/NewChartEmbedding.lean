import Foliation.AllRanks.Local.Slicing.NewChartBoundaryMonomials

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

section TPsec

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

structure IsSlicedChartEmbedding (m : ℕ) (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField) (R'E : Subalgebra k E)
    (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E) (tE : Fin Q.sliceChart.d → R'E) : Prop where
  injective : Function.Injective ι
  mem_range_iff_isAlgebraic : ∀ r : SliceCompletionWithVariable Q.sliceChart, (∃ z, ι z = r) ↔
    IsAlgebraic (Algebra.adjoin k (Set.range (fun j => ι (tE j)) ∪ Set.range (fun v => ι (yv v)))) r
  image_vars : ∀ v, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (yv v)) = newF v
  newParams_inl : ∀ i, newF (.inl i) = xtt i
  isXtt : Q.IsLiftedBoundaryParams xt m xtt
  one_le_smallness : 1 ≤ m
  isCompletionMap_slice : IsCompletionMap Q.sliceChart Q.sliceCompletionMap
  isCompletionInclusion_slice : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion
  chart_le : P.chart.R ≤ R'E
  ιR : ∀ (z : P.chart.R) (h : (z : E) ∈ R'E), ι ⟨z, h⟩ = Q.βb (Q.completionMap z)

theorem completionLaurentMonomial_natCast (b : Fin Q.sliceChart.r → ℕ) :
    algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionMonomial b) = Q.completionLaurentMonomial (fun i => (b i : ℤ)) := by
  unfold SliceLiftChoices.completionMonomial SliceLiftChoices.completionLaurentMonomial
  rw [_root_.map_prod]
  simp only [_root_.map_pow, zpow_natCast]

variable {Q} {m : ℕ} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {R'E : Subalgebra k E}
  {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}

namespace IsSlicedChartEmbedding

variable (h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE)
include h

theorem img_vars (v : Q.LiftedChartVars) : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (yv v : E) (newF v) := by
  rw [← h.image_vars v]; exact isFractionImageUnder_coe _

theorem img_boundaryVar (i : Fin Q.sliceChart.r) : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (yv (.inl i) : E) (xtt i) := by
  rw [← h.newParams_inl i]; exact h.img_vars _

theorem img_of_imgF {z : E} {x : Q.ExtendedFractionField} (hz : Q.IsFractionImage z x) : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι z x := isFractionImageUnder_of_isFractionImage Q h.chart_le h.ιR hz

theorem img_chart (z : P.chart.R) : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (z : E) (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap z))) := by
  rw [← h.ιR z (h.chart_le z.2)]; exact isFractionImageUnder_coe (⟨z, h.chart_le z.2⟩ : R'E)

theorem boundaryParam_ne_zero (i : Fin Q.sliceChart.r) : xtt i ≠ 0 := by
  obtain ⟨-, s, hs, he⟩ := h.isXtt i
  rw [he]
  intro h0
  have h1 := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (h0.trans (_root_.map_zero _).symm)
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sliceBoundaryInCompletion_ne_zero Q h.isCompletionMap_slice h.isCompletionInclusion_slice i h2
  · exact (isUnit_one_add_of_isBoundarySmall Q h.isCompletionMap_slice h.isCompletionInclusion_slice h.one_le_smallness hs i).ne_zero h2

theorem boundaryVar_ne_zero (i : Fin Q.sliceChart.r) : (yv (.inl i) : E) ≠ 0 := fun h0 =>
  h.boundaryParam_ne_zero i ((isFractionImageUnder_eq_zero_iff h.injective (h.img_boundaryVar i)).1 h0)

theorem img_prod_boundaryVar_zpow (b : Fin Q.sliceChart.r → ℤ) :
    IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (∏ i, (yv (.inl i) : E) ^ b i) (∏ i, xtt i ^ b i) :=
  isFractionImageUnder_prod h.injective _ fun i _ => isFractionImageUnder_zpow h.injective (h.img_boundaryVar i) _

theorem prod_boundaryVar_zpow_ne_zero (b : Fin Q.sliceChart.r → ℤ) : (∏ i, (yv (.inl i) : E) ^ b i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (h.boundaryVar_ne_zero i)

theorem isUnitMulLaurentMonomial_of_completion {z : E} {W : SliceCompletionWithVariable Q.sliceChart} (hW : IsUnit W) (b : Fin Q.sliceChart.r → ℤ)
    (hz : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι z (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField W * Q.completionLaurentMonomial b)) :
    ∃ w : R'E, IsUnit w ∧ z = (w : E) * ∏ i, (yv (.inl i) : E) ^ b i := by
  obtain ⟨w2, hw2, he⟩ := laurent_div_liftedBoundaryParams_eq_unit_mul Q h.isCompletionMap_slice h.isCompletionInclusion_slice h.one_le_smallness h.isXtt b W
  have h1 := isFractionImageUnder_div h.injective hz (h.img_prod_boundaryVar_zpow b)
  rw [he] at h1
  obtain ⟨z', hz'u, hz'e, -⟩ := exists_isUnit_of_isFractionImageUnder_algebraMap h.injective h.mem_range_iff_isAlgebraic (hw2.mul hW) h1
  refine ⟨z', hz'u, ?_⟩
  rw [hz'e, div_mul_cancel₀ _ (h.prod_boundaryVar_zpow_ne_zero b)]

theorem isUnitMulMonomial_of_completion {z : E} {W : SliceCompletionWithVariable Q.sliceChart} (hW : IsUnit W) (b : Fin Q.sliceChart.r → ℕ)
    (hz : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι z (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (W * Q.completionMonomial b))) :
    ∃ w : R'E, IsUnit w ∧ z = (w : E) * ∏ i, (yv (.inl i) : E) ^ b i := by
  rw [_root_.map_mul, completionLaurentMonomial_natCast] at hz
  obtain ⟨w, hw, he⟩ := h.isUnitMulLaurentMonomial_of_completion hW _ hz
  refine ⟨w, hw, ?_⟩
  rw [he]
  simp only [zpow_natCast]

end IsSlicedChartEmbedding

end TPsec

end

end Foliation.AllRanks.Local.Slicing
