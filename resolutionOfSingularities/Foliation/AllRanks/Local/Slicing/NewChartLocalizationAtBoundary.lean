import Foliation.AllRanks.Local.Slicing.NewChartPolynomialRoots

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

section Aux

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} {Q : SliceLiftChoices P}
variable {m : ℕ} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {R'E : Subalgebra k E}
  {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}

theorem IsSlicedChartEmbedding.isUnitMulBoundaryMonomial_of_lift (h : IsSlicedChartEmbedding Q m xt xtt newF R'E ι yv tE) (j0 : Fin Q.sliceChart.r) {g : P.chart.R} {gb : Q.sliceChart.R}
    {s : SliceCompletionWithVariable Q.sliceChart} {m' : ℕ} (hm' : 1 ≤ m') (hs : Q.IsBoundarySmall m' s) (hβg : Q.βb (Q.completionMap g) = Q.completionInclusion (Q.sliceCompletionMap gb) * (1 + s))
    {wg : Q.sliceChart.R} (hwg : IsUnit wg) {bg : Fin Q.sliceChart.r → ℕ} (hgb : (gb : Q.sliceAmbient) = (wg : Q.sliceAmbient) * Q.sliceChart.monomial bg) :
    IsUnitMulBoundaryMonomial yv (g : E) ∧ (g : E) ≠ 0 := by
  have hgb' : gb = wg * ∏ i, Q.sliceChart.monomialParam i ^ bg i := Subtype.ext (by rw [hgb]; simp [RationalChart.monomial])
  have hW : IsUnit (Q.completionInclusion (Q.sliceCompletionMap wg) * (1 + s)) :=
    ((hwg.map Q.sliceCompletionMap).map Q.completionInclusion).mul (isUnit_one_add_of_isBoundarySmall Q h.isCompletionMap_slice h.isCompletionInclusion_slice hm' hs j0)
  have he : Q.βb (Q.completionMap g) = Q.completionInclusion (Q.sliceCompletionMap wg) * (1 + s) * Q.completionMonomial bg := by
    rw [hβg, hgb', _root_.map_mul, _root_.map_mul, _root_.map_prod, _root_.map_prod]
    unfold SliceLiftChoices.completionMonomial SliceLiftChoices.sliceBoundaryInCompletion
    simp only [_root_.map_pow]
    ring
  have h1 := h.img_chart g
  rw [he] at h1
  obtain ⟨w, hw, hz⟩ := h.isUnitMulMonomial_of_completion hW bg h1
  refine ⟨⟨w, hw, bg, hz⟩, fun h0 => ?_⟩
  have hg0 : g = 0 := Subtype.ext h0
  rw [hg0, _root_.map_zero, _root_.map_zero] at he
  have hx : Q.completionMonomial bg ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (sliceBoundaryInCompletion_ne_zero Q h.isCompletionMap_slice h.isCompletionInclusion_slice i)
  exact mul_ne_zero hW.ne_zero hx he.symm

theorem exists_boundaryMonomial_in_base {n ρ : ℕ} (hDv : D.IsValidWithoutDensity n ρ) (hconv : D.StandingConventions) (hC : P.chart.IsOfRationalType) :
    0 < P.chart.r ∧ ∃ g1 : D.A, (g1 : E) ≠ 0 ∧ P.chart.IsUnitMulMonomial (g1 : E) ∧
      ∃ w : P.chart.R, IsUnit w ∧ ∃ b : Fin P.chart.r → ℕ, (∀ i, 1 ≤ b i) ∧ (g1 : E) = (w : E) * P.chart.monomial b := by
  obtain ⟨g, hgM, hgρ, hgP⟩ := hconv.2
  have hA := hC.2.1
  obtain ⟨w, hw, b, hgb⟩ := hA.2.2.2.2.2.2.2.1 g hgM
  obtain ⟨c, hc1, hc⟩ := hA.2.2.2.2.2.2.1 _ hgP
  have hpos := (hDv.positiveValues_mem_divisibleValueGroup _ hgP).2
  have hxp0 : ∀ i, P.chart.toAmbient (P.chart.monomialParam i) ≠ 0 := hA.2.2.2.1
  have hr : 0 < P.chart.r := by
    rcases Nat.eq_zero_or_pos P.chart.r with h0 | h0
    · exfalso
      have : (∑ i : Fin P.chart.r, (c i : ℝ) * P.chart.valuationXPrime i) = 0 := by
        rw [Finset.univ_eq_empty_iff.2 (by rw [h0]; exact Fin.isEmpty')]; simp
      rw [← hc] at this; linarith
    · exact h0
  refine ⟨hr, g, ?_, ⟨w, hw, b, hgb⟩, w, hw, b, ?_, hgb⟩
  · rw [hgb]
    refine mul_ne_zero (fun h0 => hw.ne_zero (Subtype.ext h0)) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ?_)
    intro h0
    exact hxp0 i (by rw [show P.chart.monomialParam i = 0 from Subtype.ext h0, _root_.map_zero])

  have hgR : (g : E) ∈ P.chart.R := hC.1.A_subset_R g
  have hεg : P.chart.toAmbient ⟨g, hgR⟩ = D.ρ g := hC.1.toAmbient_A g hgR
  have hgR' : (⟨g, hgR⟩ : P.chart.R) = w * ∏ i, P.chart.monomialParam i ^ b i := Subtype.ext (by rw [hgb]; simp [RationalChart.monomial])
  have hεw : ‖P.chart.toAmbient w‖ = 1 := by
    apply le_antisymm (hC.1.norm_toAmbient_le_one w)
    by_contra hlt; push_neg at hlt
    exact ((hC.1.not_isUnit_iff_norm_toAmbient_lt_one w).2 hlt) hw
  have hv : D.residueValue g = ∑ i, (b i : ℝ) * P.chart.valuationXPrime i := by
    unfold UniformizationData.residueValue RationalChart.valuationXPrime addValReal
    rw [← hεg, hgR', _root_.map_mul, _root_.map_prod, norm_mul, norm_prod, hεw, one_mul, Real.log_prod]
    · simp only [_root_.map_pow, norm_pow, Real.log_pow]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    · intro i _
      rw [_root_.map_pow, norm_pow]
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (hxp0 i))
  have hsum : ∑ i, ((c i - b i : ℤ) : ℝ) * P.chart.valuationXPrime i = 0 := by
    have : ∑ i, ((c i - b i : ℤ) : ℝ) * P.chart.valuationXPrime i = ∑ i, (c i : ℝ) * P.chart.valuationXPrime i - ∑ i, (b i : ℝ) * P.chart.valuationXPrime i := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; push_cast; ring
    rw [this, ← hc, ← hv, sub_self]
  have hli := hA.2.2.2.2.2.1
  have h0 := Fintype.linearIndependent_iff.1 hli (fun i => c i - b i) (by
    rw [← hsum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [zsmul_eq_mul])
  intro i
  have := h0 i
  have h1 := hc1 i
  omega

theorem pow_mul_mem_of_prod_monomialParam_pow_mul_mem (C : RationalChart D) {w : C.R} (hw : IsUnit w) {b : Fin C.r → ℕ} (hb : ∀ i, 1 ≤ b i) {g1 : E}
    (hg1 : g1 = (w : E) * C.monomial b) {z : E} {M : ℕ} (hz : (∏ j, ((C.monomialParam j : C.R) : E)) ^ M * z ∈ C.R) :
    g1 ^ M * z ∈ C.R := by
  have e : ∀ j, (((C.monomialParam j : C.R) : E) ^ b j) ^ M = ((C.monomialParam j : C.R) : E) ^ ((b j - 1) * M) * ((C.monomialParam j : C.R) : E) ^ M := by
    intro j
    rw [← pow_mul, ← pow_add]
    congr 1
    have := hb j
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left M (by omega))]
  have : g1 ^ M * z = ((w ^ M * ∏ j, C.monomialParam j ^ ((b j - 1) * M) : C.R) : E) * ((∏ j, ((C.monomialParam j : C.R) : E)) ^ M * z) := by
    calc g1 ^ M * z = (w : E) ^ M * (∏ j, (((C.monomialParam j : C.R) : E) ^ b j) ^ M) * z := by
          rw [hg1, mul_pow, RationalChart.monomial, Finset.prod_pow]
      _ = _ := by
          simp only [e, Finset.prod_mul_distrib]
          push_cast
          rw [Finset.prod_pow]
          ring
  rw [this]
  exact C.R.mul_mem (Subtype.mem _) hz

theorem zpow_mem_chart_of_inv_mem (C : RationalChart D) {z : E} (hz : z ∈ C.R) (hz' : z⁻¹ ∈ C.R) (c : ℤ) : z ^ c ∈ C.R := by
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact pow_mem hz n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hz' n

theorem exists_prod_monomialParam_pow_mul_laurentMonomial_mem (C : RationalChart D) (hA : C.MonomialCondition) (c : Fin C.r → ℤ) :
    ∃ M : ℕ, (∏ j, ((C.monomialParam j : C.R) : E)) ^ M * ∏ j, ((C.monomialParam j : C.R) : E) ^ c j ∈ C.R := by
  have hx0 : ∀ j, ((C.monomialParam j : C.R) : E) ≠ 0 := fun j h0 =>
    hA.2.2.2.1 j (by rw [show C.monomialParam j = 0 from Subtype.ext h0, _root_.map_zero])
  refine ⟨∑ j, (c j).natAbs, ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine prod_mem fun j _ => ?_
  have hle : (c j).natAbs ≤ ∑ j, (c j).natAbs :=
    Finset.single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have e : ((C.monomialParam j : C.R) : E) ^ (∑ j, (c j).natAbs) * ((C.monomialParam j : C.R) : E) ^ c j =
      ((C.monomialParam j : C.R) : E) ^ (((∑ j, (c j).natAbs : ℕ) : ℤ) + c j).toNat := by
    rw [← zpow_natCast, ← zpow_add₀ (hx0 j), ← zpow_natCast]
    congr 1
    have : (0 : ℤ) ≤ ((∑ j, (c j).natAbs : ℕ) : ℤ) + c j := by
      have h2 : -(c j) ≤ ((c j).natAbs : ℤ) := by rw [← Int.natAbs_neg]; exact Int.le_natAbs
      have h3 : ((c j).natAbs : ℤ) ≤ ((∑ j, (c j).natAbs : ℕ) : ℤ) := by exact_mod_cast hle
      linarith
    exact (Int.toNat_of_nonneg this).symm
  rw [e]
  exact pow_mem (C.monomialParam j).2 _

theorem exists_prod_monomialParam_pow_mul_kummer_mem (C : RationalChart D) (hA : C.MonomialCondition) (ep : Fin C.r ⊕ Fin D.numBoundary → E) (hRC : SecondGradingComparison C ep)
    (hep : ∀ b, ep b ∈ C.R ∧ (ep b)⁻¹ ∈ C.R) {k₂ : E} (al : Fin D.numBoundary → ℤ)
    (hk : k₂ * laurentMonomial (scaledBoundary C ep) (Sum.elim 0 al) ∈ C.R) :
    ∃ M : ℕ, (∏ j, ((C.monomialParam j : C.R) : E)) ^ M * (k₂ * laurentMonomial D.n al) ∈ C.R := by
  obtain ⟨w, hw, hwe⟩ := hRC.2 al
  set c' : Fin C.r → ℤ := ∑ i, al i • C.boundaryExponent i
  have hcAl : boundaryExponentSum C al = Sum.elim c' al := by
    funext v
    rcases v with j | i
    · simp [boundaryExponentSum, boundaryExponent, c', Finset.sum_apply]
    · simp [boundaryExponentSum, boundaryExponent, Finset.sum_apply, Pi.single_apply]
  have hsplit : ∀ c : Fin C.r ⊕ Fin D.numBoundary → ℤ, laurentMonomial (scaledBoundary C ep) c =
      (∏ j, scaledBoundary C ep (.inl j) ^ c (.inl j)) * ∏ i, scaledBoundary C ep (.inr i) ^ c (.inr i) := fun c => by
    unfold laurentMonomial; rw [Fintype.prod_sum_type]
  have hzs : laurentMonomial (scaledBoundary C ep) (boundaryExponentSum C al) = (∏ j, scaledBoundary C ep (.inl j) ^ c' j) * laurentMonomial (scaledBoundary C ep) (Sum.elim 0 al) := by
    rw [hcAl, hsplit, hsplit (Sum.elim 0 al)]
    simp
  obtain ⟨M, hM⟩ := exists_prod_monomialParam_pow_mul_laurentMonomial_mem C hA c'
  refine ⟨M, ?_⟩
  have e : (∏ j, ((C.monomialParam j : C.R) : E)) ^ M * (k₂ * laurentMonomial D.n al) =
      w * (∏ j, ep (.inl j) ^ c' j) * ((∏ j, ((C.monomialParam j : C.R) : E)) ^ M * ∏ j, ((C.monomialParam j : C.R) : E) ^ c' j) *
        (k₂ * laurentMonomial (scaledBoundary C ep) (Sum.elim 0 al)) := by
    rw [hwe, hzs]
    simp only [scaledBoundary, chartBoundary, RationalChart.boundary, mul_zpow, Finset.prod_mul_distrib]
    ring
  rw [e]
  refine C.R.mul_mem (C.R.mul_mem (C.R.mul_mem hw.1 ?_) hM) hk
  exact prod_mem fun j _ => zpow_mem_chart_of_inv_mem C (hep _).1 (hep _).2 _

theorem exists_isSliceFractionImage_of_prod_monomialParam_pow_mul_mem (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) {a' : Q.sliceAmbient} {M : ℕ}
    (ha : (∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient)) ^ M * a' ∈ Q.sliceChart.R) : ∃ aF : Q.ExtendedFractionField, Q.IsSliceFractionImage a' aF := by
  set bb : Q.sliceChart.R := (∏ j, Q.sliceChart.monomialParam j) ^ M
  have hbb : Q.completionInclusion (Q.sliceCompletionMap bb) = Q.boundaryProduct ^ M := by
    simp only [bb, _root_.map_pow, _root_.map_prod]; rfl
  have hPP : Q.boundaryProduct ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => sliceBoundaryInCompletion_ne_zero Q hcmpH hincl i
  have hbF : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap bb)) ≠ 0 := by
    rw [hbb]; intro h0
    exact pow_ne_zero M hPP (IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (h0.trans (_root_.map_zero _).symm))
  have hbE : (bb : Q.sliceAmbient) ≠ 0 := by
    intro h0; apply hbF; rw [show bb = 0 from Subtype.ext h0, _root_.map_zero, _root_.map_zero, _root_.map_zero]
  refine ⟨algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap ⟨_, ha⟩)) / algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap bb)),
    ⟨_, ha⟩, bb, hbE, ?_, ?_⟩
  · have : (bb : Q.sliceAmbient) = (∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient)) ^ M := by simp [bb]
    rw [this]; field_simp [show (∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient)) ^ M ≠ 0 from this ▸ hbE]
  · rw [mul_div_cancel₀ _ hbF]

end Aux

end

end Foliation.AllRanks.Local.Slicing
