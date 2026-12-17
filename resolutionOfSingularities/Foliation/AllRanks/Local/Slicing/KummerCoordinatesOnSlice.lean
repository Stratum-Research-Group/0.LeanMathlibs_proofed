import Foliation.AllRanks.Local.Slicing.CompletionImageRelations

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Statement.RationalCharts MvPowerSeries Slicing

theorem algebraMap_units_zpow' {A K : Type*} [CommRing A] [Field K] [Algebra A K] (v : Aˣ) (z : ℤ) :
    algebraMap A K ((v ^ z : Aˣ) : A) = (algebraMap A K (v : A)) ^ z := by
  calc algebraMap A K ((v ^ z : Aˣ) : A) = ((Units.map (algebraMap A K).toMonoidHom (v ^ z) : Kˣ) : K) := rfl
    _ = (((Units.map (algebraMap A K).toMonoidHom v) ^ z : Kˣ) : K) := by rw [map_zpow]
    _ = ((Units.map (algebraMap A K).toMonoidHom v : Kˣ) : K) ^ z := Units.val_zpow_eq_zpow_val _ _
    _ = _ := rfl

theorem laurentMonomial_nsmul {E : Type*} [Field E] {ι : Type*} [Fintype ι] (z : ι → E) (c : ι → ℤ) (m : ℕ) :
    laurentMonomial z (m • c) = laurentMonomial z c ^ m := by
  unfold laurentMonomial; rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun b _ => by rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast])

theorem laurentMonomial_single {E : Type*} [Field E] {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → E) (b : ι) :
    laurentMonomial z (Pi.single b 1) = z b := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single b (fun b' _ hb' => by rw [Pi.single_eq_of_ne hb', zpow_zero]) (by simp)]
  rw [Pi.single_eq_same, zpow_one]

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D}

theorem zs_ne_zero'' (hR1 : SecondGradingData P.chart P.boundaryScale P.gradingLattice P.gradingExponent) (b) : scaledBoundary P.chart P.boundaryScale b ≠ 0 := by
  classical
  intro h0
  have := hR1.2.2.2.2.2.1 {Pi.single b 1}
    (fun c hc c' hc' _ => by rw [Finset.mem_singleton] at hc hc'; rw [hc, hc'])
    (fun _ => 1) (fun _ _ => D.K.one_mem) (by rw [Finset.sum_singleton, laurentMonomial_single, h0, MulZeroClass.mul_zero])
    (Pi.single b 1) (Finset.mem_singleton_self _)
  exact one_ne_zero this

theorem zb_eq_sliceHom_zs {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (hR1R : SecondGradingInChart P.chart P.boundaryScale) (b) :
    P.sliceScaledBoundary jH b = jH ⟨_, zs_mem_chartRing hR1R b⟩ := by
  unfold SliceChoices.sliceScaledBoundary SliceChoices.sliceMapExtendByZero; rw [dif_pos (zs_mem_chartRing hR1R b)]

theorem zb_pow_mem_sliceField {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
    (hR1 : SecondGradingData P.chart P.boundaryScale P.gradingLattice P.gradingExponent) (hR1R : SecondGradingInChart P.chart P.boundaryScale) (b) : P.sliceScaledBoundary jH b ^ P.gradingExponent ∈ P.sliceField jH := by
  classical
  have hR := zs_mem_chartRing hR1R b
  have hK : scaledBoundary P.chart P.boundaryScale b ^ P.gradingExponent ∈ D.K := by
    have := (hR1.2.2.2.2.1 (P.gradingExponent • Pi.single b 1)).mpr (hR1.2.1 _)
    rwa [laurentMonomial_nsmul, laurentMonomial_single] at this
  rw [zb_eq_sliceHom_zs jH hR1R b, ← map_pow]
  have hOH : jH (⟨_, hR⟩ ^ P.gradingExponent) ∈ P.sliceBaseRing jH := by
    refine Subalgebra.mem_map.mpr ⟨_, ?_, rfl⟩
    show ((⟨_, hR⟩ ^ P.gradingExponent : P.chart.R) : E) ∈ chartIntersectBase P.chart
    rw [SubmonoidClass.coe_pow]
    exact mem_chartRing_inf_field_iff.mpr ⟨Subalgebra.pow_mem _ hR _, hK⟩
  exact IntermediateField.subset_adjoin k _ hOH

theorem exists_rootOfUnity_sliceAut_zb (Q : SliceLiftChoices P) (hR1 : SecondGradingData P.chart P.boundaryScale P.gradingLattice P.gradingExponent) (hR1R : SecondGradingInChart P.chart P.boundaryScale) (b) :
    ∃ ζ : Q.sliceAmbient, ζ ^ P.gradingExponent = 1 ∧ Q.galoisTwist (P.sliceScaledBoundary Q.sliceMap b) = ζ * P.sliceScaledBoundary Q.sliceMap b := by
  by_cases h0 : P.sliceScaledBoundary Q.sliceMap b = 0
  · exact ⟨1, one_pow _, by rw [h0, map_zero, MulZeroClass.mul_zero]⟩
  · refine ⟨Q.galoisTwist (P.sliceScaledBoundary Q.sliceMap b) / P.sliceScaledBoundary Q.sliceMap b, ?_, by rw [div_mul_cancel₀ _ h0]⟩
    have hfix : Q.galoisTwist (P.sliceScaledBoundary Q.sliceMap b ^ P.gradingExponent) = P.sliceScaledBoundary Q.sliceMap b ^ P.gradingExponent :=
      Q.galoisTwist.commutes ⟨_, zb_pow_mem_sliceField Q.sliceMap hR1 hR1R b⟩
    rw [div_pow, ← map_pow, hfix, div_self (pow_ne_zero _ h0)]

theorem rootOfUnity_isUnit_sliceChart (Q : SliceLiftChoices P) (hRat : Q.sliceChart.IsOfRationalType) (hN1 : 0 < P.gradingExponent) (ζ : Q.sliceAmbient) (hζ : ζ ^ P.gradingExponent = 1) :
    ∃ h : ζ ∈ Q.sliceChart.R, IsUnit (⟨ζ, h⟩ : Q.sliceChart.R) := by
  obtain ⟨hdvd, ζ0, hζ0κ, hprim⟩ := hRat.2.2.2.2
  have hmp : 0 < Q.sliceChart.chartRootOrder := hRat.2.1.2.1
  have : NeZero Q.sliceChart.chartRootOrder := ⟨by omega⟩
  have hdvd' : P.gradingExponent ∣ Q.sliceChart.chartRootOrder := hdvd
  have hζmp : ζ ^ Q.sliceChart.chartRootOrder = 1 := by obtain ⟨c, hc⟩ := hdvd'; rw [hc, pow_mul, hζ, one_pow]
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hζmp
  have hκ : ζ ∈ Q.sliceChart.κ := hi ▸ pow_mem hζ0κ i
  have h0 : ζ ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at hζ; exact zero_ne_one hζ
  have hR := hRat.1.isHenselizationAtOrigin.1 _ hκ
  have hinv := hRat.1.isHenselizationAtOrigin.1 _ (Q.sliceChart.κ.inv_mem hκ)
  exact ⟨hR, IsUnit.of_mul_eq_one ⟨ζ⁻¹, hinv⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h0]))⟩

theorem sliceChartHom_eq_sliceAut_of_mem_scaledBoundaryNormalization (Q : SliceLiftChoices P) (hPsi : P.IsGoodSliceChartMap Q.sliceMap Q.completionMap Q.completedDerivation Q.completedSliceElement Q.completedPoint Q.sliceChart.R Q.sliceChart.toAmbient Q.galoisTwist Q.ψ)
    (z : P.chart.R) (hz : (z : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale) :
    ((Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩ : Q.sliceChart.R) : Q.sliceAmbient) = Q.galoisTwist (Q.sliceMap z) :=
  hPsi.2.1 ⟨Q.sliceMap z, _⟩ (Subalgebra.mem_map.mpr ⟨z, hz, rfl⟩)

theorem ep_isUnit (hmp : 0 < P.chart.chartRootOrder) (hR1 : SecondGradingData P.chart P.boundaryScale P.gradingLattice P.gradingExponent) (hR1R : SecondGradingInChart P.chart P.boundaryScale) (b) :
    IsUnit (⟨P.boundaryScale b, hR1R.1 b⟩ : P.chart.R) := by
  obtain ⟨-, h0, hinv⟩ := hR1.2.2.2.1 b
  have hne : P.boundaryScale b ≠ 0 := fun h => h0 (by rw [h, zero_pow (by omega)])
  have hinvR : (P.boundaryScale b ^ P.chart.chartRootOrder)⁻¹ ∈ P.chart.R := (mem_chartRing_inf_field_iff.mp hinv).1
  have hmem : (P.boundaryScale b)⁻¹ ∈ P.chart.R := by
    have : (P.boundaryScale b)⁻¹ = P.boundaryScale b ^ (P.chart.chartRootOrder - 1) * (P.boundaryScale b ^ P.chart.chartRootOrder)⁻¹ := by
      rw [← pow_sub_one_mul (by omega : P.chart.chartRootOrder ≠ 0)]
      field_simp
    rw [this]; exact P.chart.R.mul_mem (P.chart.R.pow_mem (hR1R.1 b) _) hinvR
  exact IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext (by simp [mul_inv_cancel₀ hne]))

theorem completion_zs_eq_unit_mul_completionMonomial {n ρ : ℕ} (Q : SliceLiftChoices P) (hQ : Q.IsAdmissible n ρ) (hR1R : SecondGradingInChart P.chart P.boundaryScale) (j : Fin P.chart.r) :
    ∃ (U : SliceCompletionWithVariable Q.sliceChart) (bj : Fin Q.sliceChart.r → ℕ), IsUnit U ∧
      Q.βb (Q.completionMap ⟨scaledBoundary P.chart P.boundaryScale (.inl j), zs_mem_chartRing hR1R _⟩) = U * Q.completionMonomial bj := by
  obtain ⟨hP, -, -, hcmp, hVh, huth, -, -, -, -, -, hRat, -, h1a, -, -, -, -, hPsi, -, -, -, -, -, -, -, hβΦ,
    -⟩ := hQ
  obtain ⟨hS, hP1, hR1, -, hComp, hSlE⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  obtain ⟨hi, -, hiii, -⟩ := (h5.2.2.2 Q.completionMap hcmp).2 Q.completedDerivation hVh Q.completedSliceElement huth
  have hN1 : 0 < P.gradingExponent := hR1.1
  obtain ⟨zsR, hzsR⟩ : ∃ z : P.chart.R, z = ⟨scaledBoundary P.chart P.boundaryScale (.inl j), zs_mem_chartRing hR1R _⟩ := ⟨_, rfl⟩
  rw [← hzsR]
  obtain ⟨epR, hepR⟩ : ∃ z : P.chart.R, z = ⟨P.boundaryScale (.inl j), hR1R.1 _⟩ := ⟨_, rfl⟩
  have hepU : IsUnit epR := hepR ▸ ep_isUnit hS.isOfRationalType.2.1.2.1 hR1 hR1R _
  have hzs : zsR = epR * P.chart.monomialParam j := by rw [hzsR, hepR]; exact Subtype.ext rfl
  have hcx : Q.completionMap (P.chart.monomialParam j) = X (.inl j) := hcmp.2 (.inl j)
  obtain ⟨wv, hwv, -, hΦX⟩ := hiii (.inl j) (Or.inl rfl)
  have hΦzs : completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap zsR) = completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR) * (wv * X (.inl j)) := by
    rw [hzs, map_mul, hi.2.1, hcx, hΦX]
  have hΦu : IsUnit (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR)) := by
    refine IsUnit.of_mul_eq_one (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap ↑hepU.unit⁻¹)) ?_
    rw [← hi.2.1, ← map_mul, IsUnit.mul_val_inv, map_one, hi.2.2.1]
  have hzsO : (zsR : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by rw [hzsR]; exact zs_mem_scaledBoundaryNormalization' hR1R _
  have hψ := sliceChartHom_eq_sliceAut_of_mem_scaledBoundaryNormalization Q hPsi zsR hzsO
  obtain ⟨ζ, hζ, hgz⟩ := exists_rootOfUnity_sliceAut_zb Q hR1 hR1R (.inl j)
  obtain ⟨hζR, hζU⟩ := rootOfUnity_isUnit_sliceChart Q hRat hN1 ζ hζ
  obtain ⟨w1, hw1, b1, -, hzbeq⟩ := h1a j
  have hzbj : Q.sliceMap zsR = P.sliceScaledBoundary Q.sliceMap (.inl j) := by rw [zb_eq_sliceHom_zs Q.sliceMap hR1R, hzsR]
  have hψR : Q.ψ ⟨Q.sliceMap zsR, Q.sliceMap.mem_range_self zsR⟩ = ⟨ζ, hζR⟩ * w1 * ∏ l, Q.sliceChart.monomialParam l ^ b1 l := by
    apply Subtype.ext
    rw [hψ, hzbj, hgz, hzbeq]
    simp [RationalChart.monomial]; ring
  have hβX : Q.βb (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap zsR)) = Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap zsR, Q.sliceMap.mem_range_self zsR⟩)) :=
    hβΦ zsR
  have hθ : Q.completionInclusion (Q.sliceCompletionMap (⟨ζ, hζR⟩ * w1 * ∏ l, Q.sliceChart.monomialParam l ^ b1 l)) =
      Q.completionInclusion (Q.sliceCompletionMap (⟨ζ, hζR⟩ * w1)) * Q.completionMonomial b1 := by
    rw [map_mul Q.sliceCompletionMap, map_mul Q.completionInclusion]
    unfold SliceLiftChoices.completionMonomial SliceLiftChoices.sliceBoundaryInCompletion
    rw [map_prod, map_prod]; simp only [map_pow]
  rw [hΦzs, hψR, hθ, map_mul, map_mul] at hβX
  have hA1 : IsUnit (Q.βb (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR))) := hΦu.map Q.βb
  have hA2 : IsUnit (Q.βb wv) := hwv.map Q.βb
  refine ⟨Q.βb (Q.completionMap epR) * Q.completionInclusion (Q.sliceCompletionMap (⟨ζ, hζR⟩ * w1)) * ↑hA1.unit⁻¹ * ↑hA2.unit⁻¹, b1, ?_, ?_⟩
  · exact ((((hepU.map Q.completionMap).map Q.βb).mul (((hζU.mul hw1).map Q.sliceCompletionMap).map Q.completionInclusion)).mul
      (Units.isUnit _)).mul (Units.isUnit _)
  · have hinv1 : Q.βb (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR)) * ↑hA1.unit⁻¹ = 1 := hA1.mul_val_inv
    have hinv2 : Q.βb wv * ↑hA2.unit⁻¹ = 1 := hA2.mul_val_inv
    rw [hzs, map_mul, map_mul, hcx]
    linear_combination (-(Q.βb (Q.completionMap epR) * Q.βb (X (.inl j)))) * hinv1 -
      (Q.βb (Q.completionMap epR) * Q.βb (X (.inl j)) * Q.βb (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR)) * ↑hA1.unit⁻¹) * hinv2 +
      (Q.βb (Q.completionMap epR) * ↑hA1.unit⁻¹ * ↑hA2.unit⁻¹) * hβX

end

end Foliation.AllRanks.Local.Slicing
