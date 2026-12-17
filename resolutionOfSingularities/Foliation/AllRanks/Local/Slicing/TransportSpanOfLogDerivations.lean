import Foliation.AllRanks.Local.Slicing.ConjugatedDerivationSpan

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

set_option maxHeartbeats 8000000 in

set_option synthInstance.maxHeartbeats 400000 in
theorem restrictedFieldTransport_eq_sum_logDerivationTransport {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (θs : Derivation k E E) (hθs : θs ∈ P.sliceTangentDerivations)
    (δ : Derivation k Q.sliceAmbient Q.sliceAmbient) (hδ : P.RestrictsToSlice Q.sliceMap θs δ) (hδF : δ ∈ extendedFoliation (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap))
    {m : ℕ} (th : Fin m → Derivation k Q.sliceChart.R Q.sliceChart.R)
    (hgen : ∀ δ' ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, ∃ c : Fin m → Q.sliceChart.R, δ' = ∑ j, c j • th j)
    (thu : Fin m → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)
    (hthu : ∀ j, Q.IsMeromorphicContinuous (thu j) ∧ thu j (Q.βb Q.completedSliceElement) = 0 ∧
      ∀ z : Q.sliceChart.R, thu j (Q.completionInclusion (Q.sliceCompletionMap z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (th j z))))
    (Ybu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)
    (hYbu : Q.IsMeromorphicContinuous Ybu ∧ Ybu (Q.βb Q.completedSliceElement) = 0 ∧
      ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δ (Q.galoisTwist.symm z))) x → Ybu (Q.completionInclusion (Q.sliceCompletionMap z)) = x) :
    ∃ c : Fin m → Q.ExtendedFractionField, Ybu = ∑ j, c j • thu j := by
  classical
  obtain ⟨h, hhR, h0, hh⟩ := exists_den_conjDerivation_chart Q hQ θs hθs δ hδ
  set Dg := conjDerivation Q.galoisTwist δ with hDg
  have hDgF : Dg ∈ extendedFoliation (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) := conjDerivation_mem_extendedFoliation Q.galoisTwist δ hδF
  have hRat : Q.sliceChart.IsOfRationalType := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  have hvH : Q.sliceUniformizationData.IsValidWithoutDensity (n - 1) (ρ - 1) := hQ.2.2.2.2.2.2.2.2.2.1
  have hn := boundary_ne_zero_of_satisfiesConditionsWithoutDensity k Ω hvH
  have hb0 : ∀ b, ((Q.sliceChart.boundary b : Q.sliceChart.R) : Q.sliceAmbient) ≠ 0 := fun b => chartBoundary_ne_zero' Q.sliceChart hRat.2.1 hn b
  set B : Q.sliceChart.R := ∏ b, Q.sliceChart.boundary b with hB
  have hB0 : (B : Q.sliceAmbient) ≠ 0 := by
    rw [hB]; push_cast
    exact Finset.prod_ne_zero_iff.mpr (fun b _ => hb0 b)

  let thL : Q.sliceChart.R →ₗ[k] Q.sliceChart.R :=
    { toFun := fun z => ⟨(B : Q.sliceAmbient) * (h * Dg z), Q.sliceChart.R.mul_mem B.2 (hh z z.2)⟩
      map_add' := fun a b => by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, map_add]
        ring
      map_smul' := fun c a => by
        apply Subtype.ext
        simp only [Subalgebra.coe_smul, Derivation.map_smul, RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def]
        ring }
  let th0 : Derivation k Q.sliceChart.R Q.sliceChart.R := Derivation.mk' thL (fun a b => by
    apply Subtype.ext
    simp only [thL, LinearMap.coe_mk, AddHom.coe_mk, Subalgebra.coe_mul, Subalgebra.coe_add, smul_eq_mul,
      Derivation.leibniz]
    ring)
  have hth0 : ∀ z : Q.sliceChart.R, ((th0 z : Q.sliceChart.R) : Q.sliceAmbient) = (B : Q.sliceAmbient) * (h * Dg z) := fun z => rfl
  have hmem : th0 ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary := by
    refine Submodule.mem_inf.mpr ⟨fun b => ?_, ⟨((B : Q.sliceAmbient) * h) • Dg, Submodule.smul_mem _ _ hDgF, fun s => ?_⟩⟩
    · refine Ideal.mem_span_singleton'.mpr
        ⟨(∏ b' ∈ Finset.univ.erase b, Q.sliceChart.boundary b') * ⟨h * Dg (Q.sliceChart.boundary b), hh _ (Q.sliceChart.boundary b).2⟩, ?_⟩
      apply Subtype.ext
      rw [hth0, hB, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
      push_cast
      ring
    · rw [Derivation.smul_apply, smul_eq_mul, hth0]; ring
  obtain ⟨c, hc⟩ := hgen th0 hmem
  have hinj := chartToCompletionFraction_injective Q hQ
  have himg0 : ∀ z : Q.sliceChart.R, z ≠ 0 → chartToCompletionFraction Q z ≠ 0 := fun z hz e => hz (hinj (by rw [e, map_zero]))
  set hb : Q.sliceChart.R := ⟨h, hhR⟩ with hhb
  have hhb0 : hb ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  have hBb0 : B ≠ 0 := fun e => hB0 (congrArg Subtype.val e)
  refine ⟨fun j => chartToCompletionFraction Q (c j) / (chartToCompletionFraction Q B * chartToCompletionFraction Q hb), ?_⟩
  refine meromorphicDerivation_ext_of_chart_uth Q hQ Ybu _ (hasCommonDenominator_of_isMeromorphicContinuous Q hYbu.1)
    (hasCommonDenominator_sum Finset.univ _ (fun j _ => (hasCommonDenominator_of_isMeromorphicContinuous Q (hthu j).1).smul _)) (fun z => ?_) ?_
  · set a : Q.sliceChart.R := ⟨h * Dg z, hh z z.2⟩ with ha
    have hI : Q.IsSliceFractionImage (Q.galoisTwist (δ (Q.galoisTwist.symm z))) (chartToCompletionFraction Q a / chartToCompletionFraction Q hb) := by
      refine ⟨a, hb, h0, ?_, ?_⟩
      · show Dg z = h * Dg z / h
        field_simp
      · show chartToCompletionFraction Q a = chartToCompletionFraction Q hb * (chartToCompletionFraction Q a / chartToCompletionFraction Q hb)
        field_simp [himg0 hb hhb0]
    rw [hYbu.2.2 z _ hI, derivation_sum_apply]
    have key : chartToCompletionFraction Q (th0 z) = ∑ j, chartToCompletionFraction Q (c j) * chartToCompletionFraction Q (th j z) := by
      rw [hc, derivation_sum_apply, map_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [Derivation.smul_apply, smul_eq_mul, map_mul])
    have hBa : th0 z = B * a := Subtype.ext (by rw [hth0]; rfl)
    rw [hBa, map_mul] at key
    have e : ∀ j, ((chartToCompletionFraction Q (c j) / (chartToCompletionFraction Q B * chartToCompletionFraction Q hb)) • thu j) (Q.completionInclusion (Q.sliceCompletionMap z)) =
        chartToCompletionFraction Q (c j) * chartToCompletionFraction Q (th j z) / (chartToCompletionFraction Q B * chartToCompletionFraction Q hb) := fun j => by
      rw [Derivation.smul_apply, (hthu j).2.2 z, smul_eq_mul, ← chartToCompletionFraction_apply]; ring
    rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.sum_div, ← key]
    field_simp [himg0 hb hhb0, himg0 B hBb0]
  · rw [hYbu.2.1, derivation_sum_apply]
    exact (Finset.sum_eq_zero (fun j _ => by rw [Derivation.smul_apply, (hthu j).2.1, smul_zero])).symm

def IsTransportedAlongCompletionIn (Sp : Submodule Q.ExtendedFractionField (Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)) (Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) :
    Prop :=
  ∃ Th ∈ Sp, Q.IsMeromorphicContinuous Th ∧ ∀ f, Th (Q.βb f) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Y f))

set_option synthInstance.maxHeartbeats 400000 in
theorem isTransportedAlongCompletionIn_of_mem_span (Sp : Submodule Q.ExtendedFractionField (Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField))
    (S : Set (Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))) (hS : ∀ Y ∈ S, IsTransportedAlongCompletionIn Q Sp Y) :
    ∀ Y ∈ Submodule.span (ChartCompletion P.chart) S, IsTransportedAlongCompletionIn Q Sp Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨0, Sp.zero_mem, isMeromorphicContinuous_zero Q, fun f => by
      rw [Derivation.zero_apply, Derivation.zero_apply, map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨T1, s1, m1, e1⟩ := hx
    obtain ⟨T2, s2, m2, e2⟩ := hy
    exact ⟨T1 + T2, Sp.add_mem s1 s2, isMeromorphicContinuous_add Q m1 m2, fun f => by
      rw [Derivation.add_apply, e1, e2, Derivation.add_apply, RingHom.map_add, RingHom.map_add]⟩
  | smul a x _ hx =>
    obtain ⟨T, s, mT, e⟩ := hx
    exact ⟨algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb a) • T, Sp.smul_mem _ s, isMeromorphicContinuous_smul Q _ mT, fun f => by
      rw [Derivation.smul_apply, e, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul]⟩

set_option maxHeartbeats 4000000 in

theorem isTransportedAlongCompletionIn_of_invariantField {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (Sp : Submodule Q.ExtendedFractionField (Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField))
    (h3a : ∀ θ ∈ P.sliceTangentDerivations, ∃! Y : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), Y ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation ∧
      ∀ (z : P.chart.R) (h : θ z ∈ P.chart.R), Y (Q.completionFlowMap (Q.completionMap z)) = Q.completionFlowMap (Q.completionMap ⟨θ z, h⟩))
    (h3b : ∀ Y ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation, ∃ (m : ℕ) (a : Fin m → ChartCompletion P.chart) (θs : Fin m → Derivation k E E),
      (∀ i, Q.completedDerivation (a i) = 0 ∧ θs i ∈ P.sliceTangentDerivations) ∧
      ∀ (z : P.chart.R) (h : ∀ i, θs i z ∈ P.chart.R), Y (Q.completionFlowMap (Q.completionMap z)) = ∑ i, a i * Q.completionFlowMap (Q.completionMap ⟨θs i z, h i⟩))
    (h3c : ∀ Y ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation, (∀ z : P.chart.R, Y (Q.completionFlowMap (Q.completionMap z)) = 0) → Y = 0)
    (hδex : ∀ θ ∈ P.sliceTangentDerivations, ∃ δ : Derivation k Q.sliceAmbient Q.sliceAmbient, P.RestrictsToSlice Q.sliceMap θ δ ∧
      ∀ Ybu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, (Q.IsMeromorphicContinuous Ybu ∧ Ybu (Q.βb Q.completedSliceElement) = 0 ∧
        ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δ (Q.galoisTwist.symm z))) x → Ybu (Q.completionInclusion (Q.sliceCompletionMap z)) = x) → Ybu ∈ Sp) :
    ∀ Y ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation, IsTransportedAlongCompletionIn Q Sp Y := by
  have hP : P.IsAdmissible n ρ := hQ.1
  intro Y hY
  obtain ⟨m, a, θs, hs, hYe⟩ := h3b Y hY
  choose Yi hYi _ using fun i => h3a (θs i) (hs i).2
  choose δ hδ hδS using fun i => hδex (θs i) (hs i).2
  have hR : ∀ i (z : P.chart.R), θs i z ∈ P.chart.R := fun i z => (foliationLogDerivations_subset_chartFoliationLogDerivations P hP (hs i).2.1).2.1 z z.2
  have hgood : ∀ i, IsTransportedAlongCompletionIn Q Sp (Yi i) := by
    intro i
    obtain ⟨Ybu, hYbu⟩ := restrictedFieldTransportExists k Ω n ρ E D P Q hQ (θs i) (hs i).2 (δ i) (hδ i)
    exact ⟨Ybu, hδS i Ybu hYbu, hYbu.1,
      restrictedFieldTransport_apply_transport Q hQ (θs i) (hs i).2 (Yi i) (hYi i).1 (hYi i).2 (δ i) (hδ i) Ybu hYbu⟩
  have hsum : IsTransportedAlongCompletionIn Q Sp (∑ i, a i • Yi i) :=
    isTransportedAlongCompletionIn_of_mem_span Q Sp (Set.range Yi) (by rintro _ ⟨i, rfl⟩; exact hgood i) _
      (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  have hTTVsub : Y - ∑ i, a i • Yi i ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation := by
    refine ⟨Submodule.sub_mem _ hY.1 (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hYi i).1.1)), ?_⟩
    rw [lie_sub, lie_sum, hY.2, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero (fun i _ => lie_smul_eq_zero_of_apply_eq_zero (P := P) Q.completedDerivation (Yi i) (a i) (hs i).1 (hYi i).1.2)
  have hkill : ∀ z : P.chart.R, (Y - ∑ i, a i • Yi i) (Q.completionFlowMap (Q.completionMap z)) = 0 := by
    intro z
    rw [Derivation.sub_apply, derivation_sum_apply, hYe z (fun i => hR i z), sub_eq_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Derivation.smul_apply, smul_eq_mul, (hYi i).2 z (hR i z)]
  have e : Y = ∑ i, a i • Yi i := sub_eq_zero.mp (h3c _ hTTVsub hkill)
  rw [e]; exact hsum

set_option maxHeartbeats 8000000 in

set_option synthInstance.maxHeartbeats 400000 in
theorem fieldTransport_mem_of_generators {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (h6 : SliceProperties k Ω) {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField}
    {κ' : IntermediateField k E} {R'E : Subalgebra k E} {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E}
    {tE : Fin Q.sliceChart.d → R'E} (hNC : Q.IsLiftedChart newF ttF κ' R'E ι yv tE)
    {dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)} (hdU : Q.IsSliceVariableDerivative dU) (Sp : Submodule Q.ExtendedFractionField (Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField))
    (hdUS : (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU ∈ Sp)
    (hgood : ∀ Y ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation, IsTransportedAlongCompletionIn Q Sp Y)
    (θ : Derivation k E E) (hθ : θ ∈ P.chartFoliationLogDerivations) (θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (hθb : Q.IsMeromorphicContinuous θb)
    (hI : ∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))) : θb ∈ Sp := by
  obtain ⟨hP, hSl, hcmp, hVh, huth, -, -, hcmpH, hincl, -, -, -⟩ := postHolds_components Q hQ
  have hGG : IsFreeStronglyGoodAtCentreLocalization P.chart := hQ.2.1
  obtain ⟨-, h6'⟩ := h6 n ρ E D P hP hGG
  obtain ⟨-, -, -, h3all⟩ := h6' Q.sliceAmbient Q.sliceMap hSl
  obtain ⟨⟨-, -, -, -, h3d⟩, -⟩ := h3all Q.completionMap hcmp Q.completedDerivation hVh Q.completedSliceElement huth
  have hRat := hP.1.isOfRationalType
  have hH : IsHenselizationAtOrigin P.chart.κ P.chart.R P.chart.vars := hRat.1.isHenselizationAtOrigin
  have hk : ∀ c ∈ P.chart.κ, c ∈ P.chart.R := hH.1
  have hθR : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R := hθ.2.1
  set θh := chartCompletionDerivation P.chart hk hH hcmp hθR
  have hθh : IsCompletionDerivationExtension P.chart Q.completionMap θ θh := isCompletionDerivationExtension_chartCompletionDerivation hk hH hcmp hθR
  obtain ⟨Y, hYspan, hdec⟩ := h3d θ hθ θh hθh
  obtain ⟨ThY, hThYS, hThY, hThYe⟩ := isTransportedAlongCompletionIn_of_mem_span Q Sp _ hgood Y hYspan
  set ιb := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField with hιb
  have hinj : Function.Injective ιb := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  set m' := Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) with hm'
  have hm0 : ιb m' ≠ 0 := fun h => incl_sliceScaleMonomial_ne_zero Q hcmpH hincl (hinj (by rw [h, map_zero]))
  set Th := (ιb (Q.βb (θh Q.completedSliceElement)) * (ιb m')⁻¹) • (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU + ThY with hTh
  have hThm : Q.IsMeromorphicContinuous Th := isMeromorphicContinuous_add Q (isMeromorphicContinuous_smul Q _ (isMeromorphicContinuous_dU Q hdU)) hThY
  have hThβ : ∀ f, Th (Q.βb f) = ιb (Q.βb (θh f)) := by
    intro f
    have hc : ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) (Q.βb f) = ιb (dU (Q.βb f)) := rfl
    rw [hTh, Derivation.add_apply, Derivation.smul_apply, hc, hThYe, dU_transport_eq Q hQ hdU f, smul_eq_mul]
    conv_rhs => rw [hdec]
    rw [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, map_add, map_add, map_mul, map_mul]
    congr 1
    rw [← hm', map_mul]
    field_simp
  have hThI := isLiftedChartFractionImage_of_fieldTransport_completion Q hQ hNC θ hθ θh hθh Th hThβ
  have e : θb = Th := derivation_eq_of_isLiftedChartFractionImage Q hNC (fun z => θ z) θb Th (hasCommonDenominator_of_isMeromorphicContinuous Q hθb) (hasCommonDenominator_of_isMeromorphicContinuous Q hThm)
    hI hThI
  rw [e, hTh]
  exact Sp.add_mem (Sp.smul_mem _ hdUS) hThYS

end Foliation.AllRanks.Local.Slicing
