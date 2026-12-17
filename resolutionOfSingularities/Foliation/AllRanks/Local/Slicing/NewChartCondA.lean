import Foliation.AllRanks.Local.Slicing.NewChartMonomialTransport

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

section CondA

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} {Q : SliceLiftChoices P}
variable {m : ℕ} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {R'E : Subalgebra k E}
  {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}

theorem small_mem_maximalIdeal (Q : SliceLiftChoices P) (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) {m : ℕ} (hm : 1 ≤ m)
    {s : SliceCompletionWithVariable Q.sliceChart} (hs : Q.IsBoundarySmall m s) (j : Fin Q.sliceChart.r) : s ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
  have h1 : s ∈ Ideal.span {Q.boundaryProduct} := Ideal.pow_le_self (by omega) hs
  have hPP : Q.boundaryProduct ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Q.sliceBoundaryInCompletion (Finset.mem_univ j)
    show ∏ i, Q.sliceBoundaryInCompletion i ∈ _
    rw [hc, sliceBoundaryInCompletion_eq_X Q hcmpH hincl]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩)
  exact (Ideal.span_le.2 (Set.singleton_subset_iff.2 hPP)) h1

noncomputable def liftedChartBaseParam (Q : SliceLiftChoices P) (xw : Fin Q.sliceChart.r → E) (j : Fin Q.sliceChart.r) : E :=
  open Classical in if ∀ i, Q.sliceChart.monomialExponent i j = 0 then 1 else xw j

def liftedChartRootOrder (Q : SliceLiftChoices P) : ℕ := Nat.lcm P.chart.chartRootOrder Q.sliceChart.chartRootOrder

def liftedChartExponentMatrix (Q : SliceLiftChoices P) (i j : Fin Q.sliceChart.r) : ℤ := Q.sliceChart.monomialExponent i j * ((liftedChartRootOrder Q / Q.sliceChart.chartRootOrder : ℕ) : ℤ)

theorem liftedChart_hasValueLatticeBasis (h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE) (hC : P.chart.IsOfRationalType) (hCH : Q.sliceChart.IsOfRationalType)
    (hΓ : divisibleValueGroup Q.sliceUniformizationData.residueField = divisibleValueGroup D.residueField) (hPos : D.positiveValues ⊆ Q.slicePositives)
    (hεi : ∀ z, Q.extendedPoint (Q.completionInclusion (Q.sliceCompletionMap z)) = Q.sliceChart.toAmbient z)
    (hεl : ∀ f, ‖Q.extendedPoint f‖ < 1 ↔ f ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ)
    (hβx : ∀ j, ∃ W : SliceCompletionWithVariable Q.sliceChart, IsUnit W ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.βb (Q.completionMap (P.chart.monomialParam j)) = W * Q.completionMonomial b) (hr : 0 < P.chart.r)
    (xw : Fin Q.sliceChart.r → E) (hxK : ∀ j, xw j ∈ D.K) (hxi : ∀ j, IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (xw j) (xt j))
    (bσ : Fin D.numBoundary → Fin Q.sliceChart.r → ℤ)
    (hσ : ∀ i, ∃ x : Q.ExtendedFractionField, IsFractionImageUnder (Fb := Q.ExtendedFractionField) ι (D.n i) x ∧ newF (.inr (.inl i)) = x / ∏ j, xtt j ^ bσ i j)
    (κ' : IntermediateField k E) (yS aS : Option (Fin Q.sliceChart.c) → E)
    (rhS : Option (Fin Q.sliceChart.c) → Fin Q.sliceChart.r → ℤ) (je : Fin Q.sliceChart.c → ℕ) (e : (p : Fin Q.sliceChart.c) → Fin (je p) → E)
    (Pp : (p : Fin Q.sliceChart.c) → Polynomial (Algebra.adjoin k (Set.range (e p)))) :
    (liftedChart Q κ' R'E tE yv ((extendedPointAlgHom Q h.isCompletionMap_slice h.isCompletionInclusion_slice hεi).comp ι) (liftedChartRootOrder Q) (liftedChartBaseParam Q xw) (liftedChartExponentMatrix Q) bσ yS aS rhS je e Pp).MonomialCondition := by
  have hCA := hC.2.1
  have hCHA := hCH.2.1
  have hmpC : 0 < P.chart.chartRootOrder := hCA.2.1
  have hmpH : 0 < Q.sliceChart.chartRootOrder := hCHA.2.1

  have hpowE : ∀ i, (yv (.inl i) : E) ^ Q.sliceChart.chartRootOrder = ∏ j, xw j ^ Q.sliceChart.monomialExponent i j := by
    intro i
    have h1 := isFractionImageUnder_pow h.injective (h.img_boundaryVar i) Q.sliceChart.chartRootOrder
    have h2 := isFractionImageUnder_prod h.injective Finset.univ (fun j _ => isFractionImageUnder_zpow h.injective (hxi j) (Q.sliceChart.monomialExponent i j))
    rw [(h.isXtt i).1] at h1
    exact isFractionImageUnder_inj h.injective h1 h2

  have hnorm : ∀ i, ‖Q.extendedPoint (ι (yv (.inl i)))‖ = ‖Q.sliceChart.toAmbient (Q.sliceChart.monomialParam i)‖ := by
    intro i
    obtain ⟨-, s, hs, he⟩ := h.isXtt i
    have h1 : ι (yv (.inl i)) = Q.sliceBoundaryInCompletion i * (1 + s) :=
      IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ((h.image_vars _).trans ((h.newParams_inl i).trans he))
    have hsm := small_mem_maximalIdeal Q h.isCompletionMap_slice h.isCompletionInclusion_slice h.one_le_smallness hs i
    rw [h1, _root_.map_mul, norm_mul, _root_.map_add, _root_.map_one, norm_one_add_of_norm_lt_one ((hεl s).2 hsm), mul_one]
    show ‖Q.extendedPoint (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.monomialParam i)))‖ = _
    rw [hεi]
  have hlat : ∀ i, (liftedChart Q κ' R'E tE yv ((extendedPointAlgHom Q h.isCompletionMap_slice h.isCompletionInclusion_slice hεi).comp ι) (liftedChartRootOrder Q) (liftedChartBaseParam Q xw) (liftedChartExponentMatrix Q) bσ yS aS
      rhS je e Pp).valuationXPrime i = Q.sliceChart.valuationXPrime i := by
    intro i
    show addValReal (Q.extendedPoint (ι (yv (.inl i)))) = addValReal (Q.sliceChart.toAmbient (Q.sliceChart.monomialParam i))
    unfold addValReal
    exact congrArg (fun t => -Real.log t) (hnorm i)
  refine ⟨fun j => ?_, Nat.lcm_pos hmpC hmpH, fun i => ?_, fun i => ?_, fun i => ?_, ?_, fun γ hγ => ?_,
    fun a ha => ?_, fun a ha => ?_, fun i => ?_⟩
  ·
    show liftedChartBaseParam Q xw j ∈ D.K ∧ liftedChartBaseParam Q xw j ≠ 0
    unfold liftedChartBaseParam
    split_ifs with hcol
    · exact ⟨one_mem _, one_ne_zero⟩
    · refine ⟨hxK j, fun h0 => ?_⟩
      push_neg at hcol
      obtain ⟨i, hi⟩ := hcol
      have h1 := hpowE i
      have hz : ∏ j, xw j ^ Q.sliceChart.monomialExponent i j = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0]; exact zero_zpow _ hi)
      rw [hz] at h1
      exact h.boundaryVar_ne_zero i (pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 hmpH) |>.1 h1)
  ·
    show (yv (.inl i) : E) ^ liftedChartRootOrder Q = ∏ j, liftedChartBaseParam Q xw j ^ liftedChartExponentMatrix Q i j
    have hdiv : Q.sliceChart.chartRootOrder ∣ liftedChartRootOrder Q := Nat.dvd_lcm_right _ _
    set t := liftedChartRootOrder Q / Q.sliceChart.chartRootOrder with ht
    have hmt : liftedChartRootOrder Q = Q.sliceChart.chartRootOrder * t := (Nat.mul_div_cancel' hdiv).symm
    rw [hmt, pow_mul, hpowE i, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold liftedChartBaseParam liftedChartExponentMatrix
    rw [← ht]
    split_ifs with hcol
    · rw [hcol i]; simp
    · rw [zpow_mul, zpow_natCast]
  ·
    show Q.extendedPoint (ι (yv (.inl i))) ≠ 0
    intro h0
    have := hnorm i
    rw [h0, norm_zero] at this
    exact hCHA.2.2.2.1 i (norm_eq_zero.1 this.symm)
  · rw [hlat, ← hΓ]; exact hCHA.2.2.2.2.1 i
  · have : (liftedChart Q κ' R'E tE yv ((extendedPointAlgHom Q h.isCompletionMap_slice h.isCompletionInclusion_slice hεi).comp ι) (liftedChartRootOrder Q) (liftedChartBaseParam Q xw) (liftedChartExponentMatrix Q) bσ yS aS
      rhS je e Pp).valuationXPrime = Q.sliceChart.valuationXPrime := _root_.funext hlat
    rw [this]; exact hCHA.2.2.2.2.2.1
  · obtain ⟨c, hc1, hc⟩ := hCHA.2.2.2.2.2.2.1 γ (hPos hγ)
    exact ⟨c, hc1, by rw [hc]; simp only [hlat]; rfl⟩
  · obtain ⟨w, hw, b', he⟩ := h.unitMulMonomial_transport hβx (hCA.2.2.2.2.2.2.2.1 a ha)
    exact ⟨w, hw, b', he⟩
  · obtain ⟨g, hg⟩ := hCA.2.2.2.2.2.2.2.2.1 a ha
    obtain ⟨g', hg'⟩ := h.dvd_prod_boundaryVar_transport hβx hr g hg
    exact ⟨g', hg'⟩
  ·
    obtain ⟨x, hx, hnew⟩ := hσ i
    have h1 := isFractionImageUnder_div h.injective hx (h.img_prod_boundaryVar_zpow (bσ i))
    rw [← hnew] at h1
    have h2 := isFractionImageUnder_inj h.injective h1 (h.img_vars (.inr (.inl i)))
    show D.n i = (yv (.inr (.inl i)) : E) * ∏ j, (yv (.inl j) : E) ^ bσ i j
    rw [← h2, div_mul_cancel₀ _ (h.prod_boundaryVar_zpow_ne_zero _)]

end CondA

end

end Foliation.AllRanks.Local.Slicing
