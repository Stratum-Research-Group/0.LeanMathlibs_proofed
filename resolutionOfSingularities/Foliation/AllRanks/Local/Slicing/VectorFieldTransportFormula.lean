import Foliation.AllRanks.Local.Slicing.Statements
import Foliation.AllRanks.Local.Slicing.SliceConjugatedDerivation
import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion
import Foliation.AllRanks.Local.Slicing.DerivationExtendCompletion

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

section Eq

variable {k Rb M : Type*} [CommRing k] [CommRing Rb] [Algebra k Rb] [AddCommGroup M] [Module Rb M] [Module k M]

def derivationEqualizer (D₁ D₂ : Derivation k Rb M) : Subalgebra k Rb where
  carrier := {x | D₁ x = D₂ x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz, Derivation.leibniz, ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, map_add, ha, hb]
  algebraMap_mem' c := by
    simp only [Set.mem_setOf_eq]
    rw [Derivation.map_algebraMap, Derivation.map_algebraMap]

theorem mem_derivationEqualizer {D₁ D₂ : Derivation k Rb M} {x : Rb} : x ∈ derivationEqualizer D₁ D₂ ↔ D₁ x = D₂ x := Iff.rfl

theorem derivation_sum_apply {ι : Type*} (s : Finset ι) (D : ι → Derivation k Rb M) (x : Rb) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Derivation.add_apply, ih, Finset.sum_insert ha]

end Eq

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem powerSeriesMaximalIdeal_eq_varsIdeal (V κ : Type*) [Field κ] : CodimOne.Local.powerSeriesMaximalIdeal V κ = varsIdeal V κ := rfl

theorem dU_incl_eq_zero (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) {dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)} (hdU : Q.IsSliceVariableDerivative dU)
    (w : ChartCompletion Q.sliceChart) : dU (Q.completionInclusion w) = 0 := by
  have hT : IsTwistedDerivation Q.completionInclusion (fun w => dU (Q.completionInclusion w)) :=
    ⟨fun x y => by simp only [map_add], fun x y => by simp only [map_mul, Derivation.leibniz, smul_eq_mul]⟩
  refine twistedDerivation_eq_zero_of_C_X Q.completionInclusion (fun w => dU (Q.completionInclusion w)) hT ?_ ?_ ?_ w
  · intro N
    obtain ⟨M1, hM1⟩ := hdU.2.2.2 N
    obtain ⟨M, hM⟩ := hincl.2.2 M1
    exact ⟨M, fun x hx => hM1 _ (hM x hx)⟩
  · intro c; show dU (Q.completionInclusion _) = 0; rw [hincl.2.1 c]; exact hdU.2.2.1 c
  · intro v; show dU (Q.completionInclusion _) = 0; rw [hincl.1 v]; exact hdU.2.1 v

theorem incl_sliceScaleMonomial_ne_zero (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) :
    Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) ≠ 0 := by
  unfold sliceScaleMonomial
  rw [map_prod, map_prod]
  refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
  rw [map_pow, map_pow]
  refine pow_ne_zero _ ?_
  have e : Q.sliceCompletionMap (Q.sliceChart.monomialParam j) = MvPowerSeries.X (.inl j) := hcmpH.2 (.inl j)
  rw [e, hincl.1]
  intro h
  have := congrArg (MvPowerSeries.coeff (Finsupp.single (some (Sum.inl j) : Option (ChartVars Q.sliceChart)) 1)) h
  simp [MvPowerSeries.coeff_X] at this

section Flow

variable {n ρ : ℕ}

theorem postHolds_components (hQ : Q.IsAdmissible n ρ) :
    P.IsAdmissible n ρ ∧ P.IsSliceMap Q.sliceMap ∧ IsCompletionMap P.chart Q.completionMap ∧ IsCompletionDerivationExtension P.chart Q.completionMap P.normalizedDerivation Q.completedDerivation ∧ IsCompletionImage P.chart Q.completionMap P.sliceElement Q.completedSliceElement ∧
    P.IsGoodSliceChartMap Q.sliceMap Q.completionMap Q.completedDerivation Q.completedSliceElement Q.completedPoint Q.sliceChart.R Q.sliceChart.toAmbient Q.galoisTwist Q.ψ ∧ Function.Injective Q.ψ ∧ IsCompletionMap Q.sliceChart Q.sliceCompletionMap ∧
    IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion ∧ IsAdicContinuous Q.βb ∧
    (∀ z : P.chart.R, Q.βb (Q.completionFlowMap (Q.completionMap z)) = Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩))) ∧
    Q.βb Q.completedSliceElement = Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) * MvPowerSeries.X none := by
  obtain ⟨h1, -, h3, h4, h5, h6, -, -, -, -, -, -, -, -, -, -, -, -, h19, h20, -, -, -, h24, h25, h26, h27, h28, -⟩ := hQ
  exact ⟨h1, h3, h4, h5, h6, h19, h20, h24, h25, h26, h27, h28⟩

theorem postHolds_flow_properties (hQ : Q.IsAdmissible n ρ) :
    (∀ f g, Q.completionFlowMap (f + g) = Q.completionFlowMap f + Q.completionFlowMap g) ∧ (∀ (N : ℕ) f, f ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ N → Q.completionFlowMap f ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ N) ∧
    (∀ f, Q.completedDerivation (Q.completionFlowMap f) = 0) ∧ (∀ f, Q.completionFlowMap f - f ∈ Ideal.span {Q.completedSliceElement}) ∧ Q.completedDerivation Q.completedSliceElement = 1 ∧
    Q.completedSliceElement ∈ varsIdeal (ChartVars P.chart) P.chart.κ ∧
    (∀ (f : ChartCompletion P.chart) (M : ℕ), ∃ s ∈ Set.range Q.completionMap, f - s ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ M) := by
  obtain ⟨hP, -, hcmp, hVh, huth, -⟩ := postHolds_components Q hQ
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  obtain ⟨-, h4⟩ := h5.2.2.2 Q.completionMap hcmp
  obtain ⟨⟨hΦadd, -, -, hΦpow, hVΦ, hΦsub, -, -, -, -⟩, ⟨-, -, hVu⟩, -, -⟩ := h4 Q.completedDerivation hVh Q.completedSliceElement huth
  have hH : IsHenselizationAtOrigin P.chart.κ P.chart.R P.chart.vars := hS.isOfRationalType.1.isHenselizationAtOrigin
  obtain ⟨hk, hHL, hy, hspan, -⟩ := hH
  haveI := hHL
  obtain ⟨w, ⟨hwR, -, -⟩, hw⟩ := hSlE.2.2.1
  have hutR : P.sliceElement ∈ P.chart.R := by
    rw [show P.sliceElement = w * ((P.chart.u P.sliceCoordinate : P.chart.R) : E) from hw]; exact P.chart.R.mul_mem hwR (P.chart.u P.sliceCoordinate).2
  have hutm : (⟨P.sliceElement, hutR⟩ : P.chart.R) ∈ maximalIdeal P.chart.R := by
    have e1 : (⟨P.sliceElement, hutR⟩ : P.chart.R) = ⟨w, hwR⟩ * P.chart.u P.sliceCoordinate := Subtype.ext hw
    rw [e1]; exact Ideal.mul_mem_left _ _ (hy (.inr (.inr P.sliceCoordinate)))
  obtain ⟨hut', huthe⟩ := huth
  have huthe' : Q.completionMap ⟨P.sliceElement, hutR⟩ = Q.completedSliceElement := huthe
  have huthm : Q.completedSliceElement ∈ varsIdeal (ChartVars P.chart) P.chart.κ := by
    have h1 := chartMaximalIdeal_pow_le_comap_isCompletionMap hcmp 1 (by rw [pow_one, chartMaximalIdeal, hspan]; exact hutm)
    rw [Ideal.mem_comap, pow_one] at h1
    rw [← huthe']; exact h1
  refine ⟨hΦadd, fun N f hf => hΦpow N f hf, hVΦ, hΦsub, hVu, huthm, fun f M => ?_⟩
  refine ⟨Q.completionMap (truncationEval P.chart hk M f), ⟨_, rfl⟩, ?_⟩
  rw [isCompletionMap_map_truncationEval hcmp hk]
  have := CodimOne.PowerSeries.sub_truncTotal_mem_pow M f
  rwa [CodimOne.PowerSeries.maximalIdeal_eq_span_X] at this

theorem dU_transport_eq (hQ : Q.IsAdmissible n ρ) {dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)} (hdU : Q.IsSliceVariableDerivative dU)
    (f : ChartCompletion P.chart) : dU (Q.βb f) = Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) * Q.βb (Q.completedDerivation f) := by
  obtain ⟨-, -, -, -, -, -, -, -, hincl, hβc, hβΦ, hβu⟩ := postHolds_components Q hQ
  obtain ⟨hΦadd, hΦpow, hVΦ, hΦsub, hVu, huthm, hdense⟩ := postHolds_flow_properties Q hQ
  set m' := Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) with hm'
  have hdm : dU m' = 0 := dU_incl_eq_zero Q hincl hdU _
  let Δ : ChartCompletion P.chart → SliceCompletionWithVariable Q.sliceChart := fun f => dU (Q.βb f) - m' * Q.βb (Q.completedDerivation f)
  have hΔ : IsTwistedDerivation Q.βb Δ := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [Δ, map_add]; ring
    · simp only [Δ, map_mul, Derivation.leibniz, smul_eq_mul, map_add]; ring
  have hVc := (isTwistedDerivation_of_derivation Q.completedDerivation).map_mem_pow (varsIdeal (ChartVars P.chart) P.chart.κ)
  have hcont : ∀ N : ℕ, ∃ M : ℕ, ∀ x ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ M, Δ x ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ N := by
    intro N
    obtain ⟨M1, hM1⟩ := hdU.2.2.2 N
    obtain ⟨M2, hM2⟩ := hβc M1
    obtain ⟨M3, hM3⟩ := hβc N
    refine ⟨max M2 (M3 + 1), fun x hx => ?_⟩
    have hx2 : x ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ M2 := Ideal.pow_le_pow_right (le_max_left _ _) hx
    have hx3 : x ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ (M3 + 1) := Ideal.pow_le_pow_right (le_max_right _ _) hx
    exact sub_mem (hM1 _ (hM2 _ hx2)) (Ideal.mul_mem_left _ _ (hM3 _ (hVc M3 x hx3)))
  have hβum : Q.βb Q.completedSliceElement ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
    rw [hβu]; exact Ideal.mul_mem_left _ _ (X_mem_varsIdeal none)
  have hΔu : Δ Q.completedSliceElement = 0 := by
    simp only [Δ]
    rw [hVu, map_one, _root_.mul_one, hβu, Derivation.leibniz, hdm, hdU.1, smul_eq_mul, smul_eq_mul, MulZeroClass.mul_zero, add_zero,
      _root_.mul_one, sub_self]
  have hΔS : ∀ s ∈ Set.range Q.completionMap, Δ (Q.completionFlowMap s) = 0 := by
    rintro _ ⟨z, rfl⟩
    simp only [Δ]
    rw [hVΦ, map_zero, MulZeroClass.mul_zero, sub_zero, hβΦ]
    exact dU_incl_eq_zero Q hincl hdU _
  have := twistedDerivation_eq_zero_of_flow Q.βb Δ hΔ hcont Q.completionFlowMap hΦadd hΦpow Q.completedSliceElement hΦsub hβum hΔu (Set.range Q.completionMap) hdense hΔS f
  exact sub_eq_zero.mp this

theorem invariantField_apply_uth (hQ : Q.IsAdmissible n ρ) (Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (hY : Y ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation) :
    Y Q.completedSliceElement = 0 := by
  obtain ⟨-, -, -, -, huth, -⟩ := postHolds_components Q hQ
  obtain ⟨hut, hutc⟩ := huth
  refine Submodule.span_induction (p := fun Y _ => Y Q.completedSliceElement = 0) ?_ ?_ ?_ ?_ hY.1
  · rintro Y ⟨θ, hθ, hext⟩
    have h0 : θ P.sliceElement ∈ P.chart.R := by rw [hθ.2]; exact zero_mem _
    rw [← hutc, hext _ h0]
    have : (⟨θ P.sliceElement, h0⟩ : P.chart.R) = 0 := Subtype.ext (by simp [hθ.2])
    rw [this, map_zero]
  · simp
  · intro x y _ _ hx hy; rw [Derivation.add_apply, hx, hy, add_zero]
  · intro a x _ hx; rw [Derivation.smul_apply, hx, smul_zero]

end Flow

section Flow2

variable {n ρ : ℕ}

theorem restrictedFieldTransport_apply_transport (hQ : Q.IsAdmissible n ρ) (θs : Derivation k E E) (hθs : θs ∈ P.sliceTangentDerivations)
    (Ys : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (hYs : Ys ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation)
    (hYΦ : ∀ (z : P.chart.R) (h : θs z ∈ P.chart.R), Ys (Q.completionFlowMap (Q.completionMap z)) = Q.completionFlowMap (Q.completionMap ⟨θs z, h⟩))
    (δ : Derivation k Q.sliceAmbient Q.sliceAmbient) (hδ : P.RestrictsToSlice Q.sliceMap θs δ) (Ybu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)
    (hYbu : Q.IsMeromorphicContinuous Ybu ∧ Ybu (Q.βb Q.completedSliceElement) = 0 ∧
      ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δ (Q.galoisTwist.symm z))) x → Ybu (Q.completionInclusion (Q.sliceCompletionMap z)) = x)
    (f : ChartCompletion P.chart) : Ybu (Q.βb f) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Ys f)) := by
  obtain ⟨hP, hSl, -, -, -, hPsi, hψi, -, -, hβc, hβΦ, hβu⟩ := postHolds_components Q hQ
  obtain ⟨hΦadd, hΦpow, hVΦ, hΦsub, hVu, huthm, hdense⟩ := postHolds_flow_properties Q hQ
  obtain ⟨⟨gg, hgg0, T, hT, hTc⟩, hYu, hYv⟩ := hYbu
  set ιb := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField with hιb
  have hinj : Function.Injective ιb := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  have hR : ∀ s ∈ P.chart.R, θs s ∈ P.chart.R := (foliationLogDerivations_subset_chartFoliationLogDerivations P hP hθs.1).2.1
  let Δ : ChartCompletion P.chart → SliceCompletionWithVariable Q.sliceChart := fun f => T (Q.βb f) - gg * Q.βb (Ys f)
  have hΔ : IsTwistedDerivation Q.βb Δ := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [Δ, map_add]; ring
    · simp only [Δ, map_mul, Derivation.leibniz, smul_eq_mul, map_add]; ring
  have hYc := (isTwistedDerivation_of_derivation Ys).map_mem_pow (varsIdeal (ChartVars P.chart) P.chart.κ)
  have hcont : ∀ N : ℕ, ∃ M : ℕ, ∀ x ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ M, Δ x ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ N := by
    intro N
    obtain ⟨M1, hM1⟩ := hTc N
    obtain ⟨M2, hM2⟩ := hβc M1
    obtain ⟨M3, hM3⟩ := hβc N
    refine ⟨max M2 (M3 + 1), fun x hx => ?_⟩
    have hx2 : x ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ M2 := Ideal.pow_le_pow_right (le_max_left _ _) hx
    have hx3 : x ∈ varsIdeal (ChartVars P.chart) P.chart.κ ^ (M3 + 1) := Ideal.pow_le_pow_right (le_max_right _ _) hx
    exact sub_mem (hM1 _ (hM2 _ hx2)) (Ideal.mul_mem_left _ _ (hM3 _ (hYc M3 x hx3)))
  have hβum : Q.βb Q.completedSliceElement ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
    rw [hβu]; exact Ideal.mul_mem_left _ _ (X_mem_varsIdeal none)
  have hΔu : Δ Q.completedSliceElement = 0 := by
    simp only [Δ]
    have h1 : T (Q.βb Q.completedSliceElement) = 0 := hinj (by rw [← hT, hYu, MulZeroClass.mul_zero, map_zero])
    rw [h1, invariantField_apply_uth Q hQ Ys hYs, map_zero, MulZeroClass.mul_zero, sub_zero]
  have hΔS : ∀ s ∈ Set.range Q.completionMap, Δ (Q.completionFlowMap s) = 0 := by
    rintro _ ⟨z, rfl⟩
    simp only [Δ]
    have hz := hR z z.2
    rw [hYΦ z hz, hβΦ, hβΦ]
    have himg : Q.IsSliceFractionImage (Q.galoisTwist (δ (Q.galoisTwist.symm (Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩))))
        (ιb (Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap ⟨θs z, hz⟩, Q.sliceMap.mem_range_self _⟩)))) := by
      refine ⟨Q.ψ ⟨Q.sliceMap ⟨θs z, hz⟩, Q.sliceMap.mem_range_self _⟩, 1, by simp, ?_, by rw [map_one, map_one, map_one, _root_.one_mul]⟩
      rw [conj_restrictedDerivation_slicePsi P Q.sliceMap hP hSl Q.galoisTwist Q.ψ hPsi.2.1 hψi θs hθs δ hδ z hz, OneMemClass.coe_one, div_one]
    have h2 := hYv _ _ himg
    have h3 : T (Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩))) =
        gg * Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap ⟨θs z, hz⟩, Q.sliceMap.mem_range_self _⟩)) :=
      hinj (by rw [← hT, h2, map_mul])
    rw [h3, sub_self]
  have := twistedDerivation_eq_zero_of_flow Q.βb Δ hΔ hcont Q.completionFlowMap hΦadd hΦpow Q.completedSliceElement hΦsub hβum hΔu (Set.range Q.completionMap) hdense hΔS f
  have h4 : T (Q.βb f) = gg * Q.βb (Ys f) := sub_eq_zero.mp this
  have hgg : ιb gg ≠ 0 := fun h => hgg0 (hinj (by rw [h, map_zero]))
  apply mul_left_cancel₀ hgg
  rw [hT, h4, map_mul]

end Flow2

end Foliation.AllRanks.Local.Slicing
