import Foliation.AllRanks.Local.Slicing.LogDerivationCombination
import Foliation.AllRanks.Local.Slicing.LiftedParametersExist

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

set_option maxHeartbeats 8000000 in

set_option synthInstance.maxHeartbeats 400000 in
theorem transportSpanEquality_of_slice (h6 : SliceProperties k Ω) : TransportSpanEq k Ω := by
  intro n ρ E _ _ D P Q hQ xf xg tf tg al' yf yg fl gl hL
  refine ⟨0, fun N m _ _ xt xtt ttF yt atF newF hNP κ' R'E ι yv tE hNC dU hdU m' th hth hgen thu hthu => ?_⟩
  obtain ⟨hP, hSl, hcmp, hVh, huth, -, -, hcmpH, hincl, -, -, -⟩ := postHolds_components Q hQ
  obtain ⟨-, h6'⟩ := h6 n ρ E D P hP hQ.2.1
  obtain ⟨-, h2all, -, h3all⟩ := h6' Q.sliceAmbient Q.sliceMap hSl
  obtain ⟨-, -, -, hVTT, -⟩ := h2all
  obtain ⟨⟨-, h3a, h3b, h3c, -⟩, -⟩ := h3all Q.completionMap hcmp Q.completedDerivation hVh Q.completedSliceElement huth
  set SL := Submodule.span Q.ExtendedFractionField {θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField | Q.IsMeromorphicContinuous θb ∧
      ∃ θ ∈ P.chartFoliationLogDerivations, ∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))} with hSL
  set SR := Submodule.span Q.ExtendedFractionField (insert ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) (Set.range thu)) with hSR
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro θb ⟨hθb, θ, hθ, hI⟩
    have hδex : ∀ θs ∈ P.sliceTangentDerivations, ∃ δ : Derivation k Q.sliceAmbient Q.sliceAmbient, P.RestrictsToSlice Q.sliceMap θs δ ∧
        ∀ Ybu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, (Q.IsMeromorphicContinuous Ybu ∧ Ybu (Q.βb Q.completedSliceElement) = 0 ∧
          ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δ (Q.galoisTwist.symm z))) x → Ybu (Q.completionInclusion (Q.sliceCompletionMap z)) = x) → Ybu ∈ SR := by
      intro θs hθs
      obtain ⟨δ, hδ, hδF⟩ := exists_restrictedDerivation_mem_extendedFoliation Q hQ h6 θs hθs
      refine ⟨δ, hδ, fun Ybu hYbu => ?_⟩
      obtain ⟨c, hc⟩ := restrictedFieldTransport_eq_sum_logDerivationTransport Q hQ θs hθs δ hδ hδF th hgen thu hthu Ybu hYbu
      rw [hc]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
    exact fieldTransport_mem_of_generators Q hQ h6 hNC hdU SR (Submodule.subset_span (Set.mem_insert _ _))
      (isTransportedAlongCompletionIn_of_invariantField Q hQ SR h3a h3b h3c hδex) θ hθ θb hθb hI
  · have hgenL : ∀ θ ∈ P.sliceTangentDerivations, ∀ θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), IsCompletionDerivationExtension P.chart Q.completionMap θ θh →
        IsTransportedAlongCompletionIn Q SL θh := by
      intro θ hθ θh hθh
      have hθR : θ ∈ P.chartFoliationLogDerivations := foliationLogDerivations_subset_chartFoliationLogDerivations P hP hθ.1
      obtain ⟨Th, hThm, hThe⟩ := exists_fieldTransport_completion Q hQ h6 θ hθR θh hθh
      exact ⟨Th, Submodule.subset_span ⟨hThm, θ, hθR, isLiftedChartFractionImage_of_fieldTransport_completion Q hQ hNC θ hθR θh hθh Th hThe⟩, hThm, hThe⟩
    rw [Submodule.span_le]
    rintro x (rfl | ⟨j, rfl⟩)
    ·
      set ιb := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField with hιb
      have hinj : Function.Injective ιb := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
      set me' := Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) with hme'
      have hm0 : ιb me' ≠ 0 := fun h => incl_sliceScaleMonomial_ne_zero Q hcmpH hincl (hinj (by rw [h, map_zero]))
      set Th := (ιb me')⁻¹ • (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU with hTh
      have hThm : Q.IsMeromorphicContinuous Th := isMeromorphicContinuous_smul Q _ (isMeromorphicContinuous_dU Q hdU)
      have hThe : ∀ f, Th (Q.βb f) = ιb (Q.βb (Q.completedDerivation f)) := by
        intro f
        have hc : ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) (Q.βb f) = ιb (dU (Q.βb f)) := rfl
        rw [hTh, Derivation.smul_apply, hc, dU_transport_eq Q hQ hdU f, smul_eq_mul, map_mul, ← hme',
          inv_mul_cancel_left₀ hm0]
      have hVR : P.normalizedDerivation ∈ P.chartFoliationLogDerivations := foliationLogDerivations_subset_chartFoliationLogDerivations P hP hVTT
      have hThS : Th ∈ SL :=
        Submodule.subset_span ⟨hThm, P.normalizedDerivation, hVR, isLiftedChartFractionImage_of_fieldTransport_completion Q hQ hNC P.normalizedDerivation hVR Q.completedDerivation hVh Th hThe⟩
      have e : (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU = ιb me' • Th := by
        rw [hTh, smul_smul, mul_inv_cancel₀ hm0, one_smul]
      show (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU ∈ SL
      rw [e]; exact SL.smul_mem _ hThS
    · obtain ⟨Nn, c, θi, δi, Ybu, hi, hsum⟩ := logDerivationTransport_eq_sum_restrictedFieldTransport Q hQ (th j) (hth j) (thu j) (hthu j)
      show thu j ∈ SL
      rw [hsum]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
        (restrictedFieldTransport_mem_of_generators Q hQ h6 SL hgenL (θi i) (hi i).1 (δi i) (hi i).2.1 (Ybu i) (hi i).2.2))

theorem vectorFieldTransport (hN : CodimOne.ExternalFacts.AlgebraicPowerSeriesIsHenselization.{u}) (h6 : SliceProperties k Ω) : VectorFieldTransportToCompletion k Ω :=
  vectorFieldTransport_of_slice_spanEquality k Ω (liftedChart_of_algebraicPowerSeriesIsHenselization k Ω hN) h6 (transportSpanEquality_of_slice k Ω h6)

end Foliation.AllRanks.Local.Slicing
