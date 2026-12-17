import Foliation.AllRanks.Local.Slicing.NewChartQuotientsOfFlowLifts

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

section LiftY

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} {Q : SliceLiftChoices P}
variable {m : ℕ} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {R'E : Subalgebra k E}
  {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}

namespace IsSlicedChartEmbedding

variable (h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE)
include h

theorem img_centre_boundaryVar (v : Q.LiftedChartVars) {y : E} {x : Q.ExtendedFractionField} (b : Fin Q.sliceChart.r → ℤ) (hx : IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι y x)
    (hnew : newF v = x / ∏ j, xtt j ^ b j) : (yv v : E) * ∏ j, (yv (.inl j) : E) ^ b j = y := by
  have h1 := isFractionImageUnder_div h.injective hx (h.img_prod_boundaryVar_zpow b)
  rw [← hnew] at h1
  have h2 := isFractionImageUnder_inj h.injective (h.img_vars v) h1
  rw [h2, div_mul_cancel₀ _ (h.prod_boundaryVar_zpow_ne_zero b)]

theorem isSlicedChartQuotient_phiN_div_kummer (j0 : Fin Q.sliceChart.r) (h91 : LiftsBoundedUnitMonomialUpToSmall Q) (hAH : ∀ z ∈ P.sliceAffineRing Q.sliceMap, z ∈ Q.sliceChart.R)
    (hO1 : ∀ N, ∀ f ∈ chartIntersectBase P.chart, truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ chartIntersectBase P.chart)
    (hβx : ∀ j, ∃ W : SliceCompletionWithVariable Q.sliceChart, IsUnit W ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.βb (Q.completionMap (P.chart.monomialParam j)) = W * Q.completionMonomial b) (hAK : D.A ≤ D.K.toSubalgebra)
    (hNote : ∀ z ∈ chartIntersectBase P.chart, ∃ f g : D.A, (g : E) ≠ 0 ∧ z = (f : E) / g ∧ P.chart.IsUnitMulMonomial (g : E))
    (hm0 : 0 < D.rootOrder) (hnK : ∀ i, D.n i ^ D.rootOrder ∈ D.K) (hCA : P.chart.MonomialCondition) (hRC : SecondGradingComparison P.chart P.boundaryScale)
    (hep : ∀ b, P.boundaryScale b ∈ P.chart.R ∧ (P.boundaryScale b)⁻¹ ∈ P.chart.R) (hOshR : ∀ z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, z ∈ P.chart.R)
    (hHD : ∀ N c z, IsHomogeneousForSecondGrading P.chart P.boundaryScale c z → IsHomogeneousForSecondGrading P.chart P.boundaryScale c (truncatedFlow P.normalizedDerivation P.sliceElement N z))
    (hOshN : ∀ N, ∀ f ∈ scaledBoundaryNormalization P.chart P.boundaryScale, truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ scaledBoundaryNormalization P.chart P.boundaryScale)
    (g1 : D.A) (hg10 : (g1 : E) ≠ 0) (hg1m : P.chart.IsUnitMulMonomial (g1 : E)) {w1 : P.chart.R} (hw1 : IsUnit w1)
    {b1 : Fin P.chart.r → ℕ} (hb1 : ∀ i, 1 ≤ b1 i) (hg1 : (g1 : E) = (w1 : E) * P.chart.monomial b1)
    (al : Fin D.numBoundary → ℤ) {f g : E} (N : ℕ) (hfO : f ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (hfH : IsHomogeneousForSecondGrading P.chart P.boundaryScale (Sum.elim 0 al) f)
    (hG : IsLiftOfBoundedMonomial Q g N) :
    IsSlicedChartQuotient yv (truncatedFlow P.normalizedDerivation P.sliceElement N f / laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 al) / truncatedFlow P.normalizedDerivation P.sliceElement N g * laurentMonomial D.n al) ∧
                         D.IsHomogeneous (truncatedFlow P.normalizedDerivation P.sliceElement N f / laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 al) / truncatedFlow P.normalizedDerivation P.sliceElement N g * laurentMonomial D.n al) := by
  obtain ⟨hgO, gb, hgA, hg0, hjg, wg, hwg, bg, hbg, hgb⟩ := hG
  obtain ⟨hUM, hne⟩ := h.isUnitMulBoundaryMonomial_phiN j0 h91 hAH hO1 hgA hg0 hgO hjg hwg hgb N hbg
  obtain ⟨k₂, hk₂K, hk₂⟩ := hHD N _ f hfH
  have hvK : truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ D.K := (hO1 N g hgO).2
  by_cases hZ : laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 al) = 0
  · rw [hZ, div_zero, zero_div, zero_mul]
    exact ⟨isSlicedChartQuotient_zero, ⟨0, zero_mem _, 0, by simp⟩⟩
  have hy : truncatedFlow P.normalizedDerivation P.sliceElement N f / laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 al) / truncatedFlow P.normalizedDerivation P.sliceElement N g * laurentMonomial D.n al =
      k₂ * laurentMonomial D.n al / truncatedFlow P.normalizedDerivation P.sliceElement N g := by
    rw [hk₂]; field_simp
  rw [hy]
  refine ⟨?_, ⟨k₂ / truncatedFlow P.normalizedDerivation P.sliceElement N g, div_mem hk₂K hvK, al, by unfold laurentMonomial; ring⟩⟩
  have hk : k₂ * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 al) ∈ P.chart.R := by
    rw [← hk₂]; exact hOshR _ (hOshN N f hfO)
  obtain ⟨M, hM⟩ := exists_prod_monomialParam_pow_mul_kummer_mem P.chart hCA P.boundaryScale hRC hep al hk
  have hR := pow_mul_mem_of_prod_monomialParam_pow_mul_mem P.chart hw1 hb1 hg1 hM
  exact h.exists_homog_quotient_of_kummer hβx hAK hNote hm0 hnK hk₂K al g1 hg10 hg1m M hR (hO1 N g hgO) hne hUM

end IsSlicedChartEmbedding

end LiftY

end

end Foliation.AllRanks.Local.Slicing
