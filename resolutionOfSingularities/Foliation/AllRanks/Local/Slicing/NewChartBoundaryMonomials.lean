import Foliation.AllRanks.Local.Slicing.NewChartIsChart

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

theorem isUnit_of_isUnit_pow {A : Type*} [CommMonoid A] {a : A} {N : ℕ} (hN : 0 < N) (h : IsUnit (a ^ N)) : IsUnit a :=
  (isUnit_pow_iff (Nat.pos_iff_ne_zero.1 hN)).1 h

theorem isUnit_of_isUnitIn {k E : Type u} [Field k] [Field E] [Algebra k E] {S T : Subalgebra k E} (hST : S ≤ T) {z : E}
    (h : IsUnitIn S z) : IsUnit (⟨z, hST h.1⟩ : T) :=
  IsUnit.of_mul_eq_one (b := ⟨z⁻¹, hST h.2.2⟩) (Subtype.ext (by
    show z * z⁻¹ = 1
    exact mul_inv_cancel₀ h.2.1))

theorem isUnit_of_inv_mem_subalgebra {k E : Type u} [Field k] [Field E] [Algebra k E] {T : Subalgebra k E} (z : T)
    (hz : (z : E) ≠ 0) (hi : (z : E)⁻¹ ∈ T) : IsUnit z :=
  IsUnit.of_mul_eq_one (b := ⟨(z : E)⁻¹, hi⟩) (Subtype.ext (by
    show (z : E) * (z : E)⁻¹ = 1
    exact mul_inv_cancel₀ hz))

section Mon

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem monomialParam_ne_zero_of_hasValueLatticeBasis {D' : UniformizationData k Ω Q.sliceAmbient} {C : RationalChart D'} (hA : C.MonomialCondition) (i : Fin C.r) :
    ((C.monomialParam i : C.R) : Q.sliceAmbient) ≠ 0 := by
  intro h
  have h0 : C.monomialParam i = 0 := Subtype.ext h
  exact hA.2.2.2.1 i (by rw [h0, _root_.map_zero])

theorem slicePsi_monomialParam_eq_unit_mul_monomial (hmp : 0 < P.chart.chartRootOrder) (hR1 : SecondGradingData P.chart P.boundaryScale P.gradingLattice P.gradingExponent) (hR1R : SecondGradingInChart P.chart P.boundaryScale)
    (hzs : ∀ b, scaledBoundary P.chart P.boundaryScale b ∈ scaledBoundaryNormalization P.chart P.boundaryScale)
    (hPsi : P.IsGoodSliceChartMap Q.sliceMap Q.completionMap Q.completedDerivation Q.completedSliceElement Q.completedPoint Q.sliceChart.R Q.sliceChart.toAmbient Q.galoisTwist Q.ψ)
    (h81a : ∀ i, ∃ w : Q.sliceChart.R, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ j, 1 ≤ b j) ∧
      P.sliceScaledBoundary Q.sliceMap (.inl i) = (w : Q.sliceAmbient) * Q.sliceChart.monomial b)
    (hMP : ∀ i, ∃ a ∈ Q.sliceMonomials, ∃ b ∈ Q.sliceMonomials, (b : Q.sliceAmbient) ≠ 0 ∧ P.sliceScaledBoundary Q.sliceMap (.inl i) ^ P.gradingExponent = (a : Q.sliceAmbient) / b)
    (hCH : Q.sliceChart.IsOfRationalType) (j : Fin P.chart.r) :
    ∃ U : Q.sliceChart.R, IsUnit U ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.ψ ⟨Q.sliceMap (P.chart.monomialParam j), Q.sliceMap.mem_range_self _⟩ = U * ∏ i, Q.sliceChart.monomialParam i ^ b i := by
  obtain ⟨hN1, -, -, hepU, -⟩ := hR1
  have hepR := hR1R.1

  have hepu : IsUnit (⟨P.boundaryScale (.inl j), hepR _⟩ : P.chart.R) := by
    have hu := isUnit_of_isUnitIn (inf_le_left : chartIntersectBase P.chart ≤ P.chart.R) (hepU (.inl j))
    refine isUnit_of_isUnit_pow (N := P.chart.chartRootOrder) hmp ?_
    have e1 : (⟨P.boundaryScale (.inl j), hepR _⟩ : P.chart.R) ^ P.chart.chartRootOrder = ⟨P.boundaryScale (.inl j) ^ P.chart.chartRootOrder, (hepU (.inl j)).1.1⟩ :=
      Subtype.ext (by simp)
    rw [e1]; exact hu
  have hzsR : scaledBoundary P.chart P.boundaryScale (.inl j) ∈ P.chart.R := P.chart.R.mul_mem (hepR _) (P.chart.monomialParam j).2
  have hzsR_eq : (⟨_, hzsR⟩ : P.chart.R) = ⟨P.boundaryScale (.inl j), hepR _⟩ * P.chart.monomialParam j := Subtype.ext rfl
  have hOsh : Q.sliceMap ⟨_, hzsR⟩ ∈ P.sliceScaledNormalization Q.sliceMap := ⟨⟨_, hzsR⟩, hzs (.inl j), rfl⟩
  have hψg := hPsi.2.1 ⟨Q.sliceMap ⟨_, hzsR⟩, Q.sliceMap.mem_range_self _⟩ hOsh
  have hzb : P.sliceScaledBoundary Q.sliceMap (.inl j) = Q.sliceMap ⟨_, hzsR⟩ := by
    unfold SliceChoices.sliceScaledBoundary SliceChoices.sliceMapExtendByZero; rw [dif_pos hzsR]
  obtain ⟨w, hw, b, hb1, hzbw⟩ := h81a j
  obtain ⟨a0, ha0, b0, hb0, hb0ne, hpow⟩ := hMP j
  have hKmem : P.sliceScaledBoundary Q.sliceMap (.inl j) ^ P.gradingExponent ∈ P.sliceField Q.sliceMap := by
    rw [hpow]; exact div_mem a0.2.2 b0.2.2
  have hgfix : Q.galoisTwist (P.sliceScaledBoundary Q.sliceMap (.inl j) ^ P.gradingExponent) = P.sliceScaledBoundary Q.sliceMap (.inl j) ^ P.gradingExponent :=
    Q.galoisTwist.commutes (⟨_, hKmem⟩ : P.sliceField Q.sliceMap)
  have hCA := hCH.2.1
  have hxmon : Q.sliceChart.monomial b ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (monomialParam_ne_zero_of_hasValueLatticeBasis Q hCA i)
  have hwne : (w : Q.sliceAmbient) ≠ 0 := fun h => hw.ne_zero (Subtype.ext h)
  have hzbne : P.sliceScaledBoundary Q.sliceMap (.inl j) ≠ 0 := by rw [hzbw]; exact mul_ne_zero hwne hxmon
  set ζ := Q.galoisTwist (P.sliceScaledBoundary Q.sliceMap (.inl j)) / P.sliceScaledBoundary Q.sliceMap (.inl j) with hζ
  have hζN : ζ ^ P.gradingExponent = 1 := by
    rw [hζ, div_pow, ← _root_.map_pow, hgfix, div_self (pow_ne_zero _ hzbne)]
  obtain ⟨hdvd, ζ0, hζ0κ, hζ0⟩ := hCH.2.2.2.2
  have hζmp : ζ ^ Q.sliceChart.chartRootOrder = 1 := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, pow_mul]
    show (ζ ^ P.gradingExponent) ^ c = 1
    rw [hζN, one_pow]
  haveI : NeZero Q.sliceChart.chartRootOrder := ⟨hCA.2.1.ne'⟩
  obtain ⟨i0, -, hi0⟩ := hζ0.eq_pow_of_pow_eq_one hζmp
  have hζκ : ζ ∈ Q.sliceChart.κ := hi0 ▸ pow_mem hζ0κ i0
  have hζne : ζ ≠ 0 := fun h => by rw [h, zero_pow (Nat.pos_iff_ne_zero.1 hN1)] at hζN; exact zero_ne_one hζN
  have hCκ := hCH.1.isHenselizationAtOrigin.1
  let ζR : Q.sliceChart.R := ⟨ζ, hCκ ζ hζκ⟩
  have hζu : IsUnit ζR := isUnit_of_inv_mem_subalgebra ζR hζne (hCκ _ (inv_mem hζκ))

  have hψep : IsUnit (Q.ψ ⟨Q.sliceMap ⟨P.boundaryScale (.inl j), hepR _⟩, Q.sliceMap.mem_range_self _⟩) :=
    (hepu.map Q.sliceMap.rangeRestrict).map Q.ψ
  have hmul : Q.ψ ⟨Q.sliceMap ⟨_, hzsR⟩, Q.sliceMap.mem_range_self _⟩ =
      Q.ψ ⟨Q.sliceMap ⟨P.boundaryScale (.inl j), hepR _⟩, Q.sliceMap.mem_range_self _⟩ *
        Q.ψ ⟨Q.sliceMap (P.chart.monomialParam j), Q.sliceMap.mem_range_self _⟩ := by
    rw [← _root_.map_mul]
    congr 1
    apply Subtype.ext
    show Q.sliceMap ⟨_, hzsR⟩ = Q.sliceMap ⟨P.boundaryScale (.inl j), hepR _⟩ * Q.sliceMap (P.chart.monomialParam j)
    rw [← _root_.map_mul, ← hzsR_eq]
  refine ⟨↑hψep.unit⁻¹ * ζR * w, ((Units.isUnit _).mul hζu).mul hw, b, hb1, ?_⟩
  have hgz : (Q.ψ ⟨Q.sliceMap ⟨_, hzsR⟩, Q.sliceMap.mem_range_self _⟩ : Q.sliceAmbient) = ζ * ((w : Q.sliceAmbient) * Q.sliceChart.monomial b) := by
    rw [hψg]
    show Q.galoisTwist (Q.sliceMap ⟨_, hzsR⟩) = _
    rw [← hzb, ← hzbw, hζ, div_mul_cancel₀ _ hzbne]
  have key : Q.ψ ⟨Q.sliceMap (P.chart.monomialParam j), Q.sliceMap.mem_range_self _⟩ =
      ↑hψep.unit⁻¹ * Q.ψ ⟨Q.sliceMap ⟨_, hzsR⟩, Q.sliceMap.mem_range_self _⟩ := by
    rw [hmul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  rw [key]
  apply Subtype.ext
  have hx : ((∏ i, Q.sliceChart.monomialParam i ^ b i : Q.sliceChart.R) : Q.sliceAmbient) = Q.sliceChart.monomial b := by
    simp [RationalChart.monomial]
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, hgz, hx]
  ring

theorem transport_completion_monomialParam_eq_unit_mul_monomial (hmp : 0 < P.chart.chartRootOrder) (hR1 : SecondGradingData P.chart P.boundaryScale P.gradingLattice P.gradingExponent) (hR1R : SecondGradingInChart P.chart P.boundaryScale)
    (hzs : ∀ b, scaledBoundary P.chart P.boundaryScale b ∈ scaledBoundaryNormalization P.chart P.boundaryScale)
    (hPsi : P.IsGoodSliceChartMap Q.sliceMap Q.completionMap Q.completedDerivation Q.completedSliceElement Q.completedPoint Q.sliceChart.R Q.sliceChart.toAmbient Q.galoisTwist Q.ψ)
    (h81a : ∀ i, ∃ w : Q.sliceChart.R, IsUnit w ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ j, 1 ≤ b j) ∧
      P.sliceScaledBoundary Q.sliceMap (.inl i) = (w : Q.sliceAmbient) * Q.sliceChart.monomial b)
    (hMP : ∀ i, ∃ a ∈ Q.sliceMonomials, ∃ b ∈ Q.sliceMonomials, (b : Q.sliceAmbient) ≠ 0 ∧ P.sliceScaledBoundary Q.sliceMap (.inl i) ^ P.gradingExponent = (a : Q.sliceAmbient) / b)
    (hCH : Q.sliceChart.IsOfRationalType) (hcmp : IsCompletionMap P.chart Q.completionMap)
    (hΦX : ∀ j : Fin P.chart.r, ∃ w : ChartCompletion P.chart, IsUnit w ∧
      Q.completionFlowMap (MvPowerSeries.X (.inl j)) = w * MvPowerSeries.X (.inl j))
    (hβΦ : ∀ z : P.chart.R, Q.βb (Q.completionFlowMap (Q.completionMap z)) = Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩)))
    (j : Fin P.chart.r) :
    ∃ W : SliceCompletionWithVariable Q.sliceChart, IsUnit W ∧ ∃ b : Fin Q.sliceChart.r → ℕ, (∀ i, 1 ≤ b i) ∧
      Q.βb (Q.completionMap (P.chart.monomialParam j)) = W * Q.completionMonomial b := by
  obtain ⟨U, hU, b, hb1, hψ⟩ := slicePsi_monomialParam_eq_unit_mul_monomial Q hmp hR1 hR1R hzs hPsi h81a hMP hCH j
  obtain ⟨wΦ, hwΦ, hΦ⟩ := hΦX j
  have hc : Q.completionMap (P.chart.monomialParam j) = MvPowerSeries.X (.inl j) := hcmp.2 (.inl j)
  have h1 := hβΦ (P.chart.monomialParam j)
  rw [hc, hΦ, _root_.map_mul, hψ, _root_.map_mul, _root_.map_mul, _root_.map_prod, _root_.map_prod] at h1
  have hβu : IsUnit (Q.βb wΦ) := hwΦ.map Q.βb
  refine ⟨↑hβu.unit⁻¹ * Q.completionInclusion (Q.sliceCompletionMap U), (Units.isUnit _).mul ((hU.map Q.sliceCompletionMap).map Q.completionInclusion), b, hb1, ?_⟩
  have e2 : Q.completionMonomial b = ∏ i, Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.monomialParam i ^ b i)) := by
    unfold SliceLiftChoices.completionMonomial SliceLiftChoices.sliceBoundaryInCompletion; simp only [_root_.map_pow]
  rw [hc, mul_assoc, e2, ← h1, ← mul_assoc, IsUnit.val_inv_mul, one_mul]

end Mon

end

end Foliation.AllRanks.Local.Slicing
