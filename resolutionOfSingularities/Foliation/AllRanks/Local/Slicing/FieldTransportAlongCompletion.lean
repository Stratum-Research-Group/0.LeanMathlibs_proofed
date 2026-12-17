import Foliation.AllRanks.Local.Slicing.FieldTransportAlgebraicOverChart

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem exists_dU : ∃ dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart), Q.IsSliceVariableDerivative dU := by
  set T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) :=
    optionVarDerivation (0 : Derivation k (MvPowerSeries (ChartVars Q.sliceChart) Q.sliceChart.κ) (MvPowerSeries (ChartVars Q.sliceChart) Q.sliceChart.κ)) 1
  refine ⟨T, ?_, fun v => ?_, fun c => ?_, fun N => ⟨N + 1, fun x hx => (isTwistedDerivation_of_derivation T).map_mem_pow _ N x hx⟩⟩
  · rw [optionVarDerivation_apply, optionVarDerivationFun_X_none, map_one]
  · rw [← optionEquivLeft_symm_C_X, optionVarDerivation_apply, optionVarDerivationFun_C, Derivation.zero_apply, map_zero, map_zero]
  · rw [← optionEquivLeft_symm_C_C, optionVarDerivation_apply, optionVarDerivationFun_C, Derivation.zero_apply, map_zero, map_zero]

set_option maxHeartbeats 4000000 in

set_option synthInstance.maxHeartbeats 150000 in
theorem exists_fieldTransport_completion {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (h6 : SliceProperties k Ω) (θ : Derivation k E E) (hθ : θ ∈ P.chartFoliationLogDerivations)
    (θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (hθh : IsCompletionDerivationExtension P.chart Q.completionMap θ θh) :
    ∃ Th : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous Th ∧
      ∀ f, Th (Q.βb f) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (θh f)) := by
  obtain ⟨hP, hSl, hcmp, hVh, huth, -, -, hcmpH, hincl, -, -, -⟩ := postHolds_components Q hQ
  have hGG : IsFreeStronglyGoodAtCentreLocalization P.chart := hQ.2.1
  obtain ⟨-, h6'⟩ := h6 n ρ E D P hP hGG
  obtain ⟨-, -, h4all, h3all⟩ := h6' Q.sliceAmbient Q.sliceMap hSl
  obtain ⟨-, -, -, zbs, -, -, h4⟩ := h4all
  have h36 := h3all Q.completionMap hcmp Q.completedDerivation hVh Q.completedSliceElement huth
  obtain ⟨⟨-, h3a, h3b, h3c, h3d⟩, -⟩ := h36
  obtain ⟨Y, hYspan, hdec⟩ := h3d θ hθ θh hθh
  obtain ⟨ThY, hThY, hThYe⟩ := isTransportedAlongCompletion_of_mem_span Q _ (isTransportedAlongCompletion_of_invariantField Q hQ h3a h3b h3c (exists_restrictedDerivation Q zbs h4)) Y hYspan
  obtain ⟨dU, hdU⟩ := exists_dU Q
  set ιb := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField with hιb
  have hinj : Function.Injective ιb := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  set m' := Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) with hm'
  have hm0 : ιb m' ≠ 0 := fun h => incl_sliceScaleMonomial_ne_zero Q hcmpH hincl (hinj (by rw [h, map_zero]))
  refine ⟨(ιb (Q.βb (θh Q.completedSliceElement)) * (ιb m')⁻¹) • (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU + ThY,
    isMeromorphicContinuous_add Q (isMeromorphicContinuous_smul Q _ (isMeromorphicContinuous_dU Q hdU)) hThY, fun f => ?_⟩
  have hc : ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) (Q.βb f) = ιb (dU (Q.βb f)) := rfl
  rw [Derivation.add_apply, Derivation.smul_apply, hc, hThYe, dU_transport_eq Q hQ hdU f, smul_eq_mul]
  conv_rhs => rw [hdec]
  rw [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, map_add, map_add, map_mul, map_mul]
  congr 1
  rw [← hm', map_mul]
  field_simp

end Foliation.AllRanks.Local.Slicing
