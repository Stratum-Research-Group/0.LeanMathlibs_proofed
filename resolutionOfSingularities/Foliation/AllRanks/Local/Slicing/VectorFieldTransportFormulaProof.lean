import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Local.Slicing.VectorFieldTransportFormula

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem hasCommonDenominator_of_isMeromorphicContinuous {θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField} (h : Q.IsMeromorphicContinuous θb) : HasCommonDenominator θb := by
  obtain ⟨g, hg, T, hT, -⟩ := h
  exact ⟨g, hg, fun x => ⟨T x, hT x⟩⟩

theorem mem_derivationEqualizer_of_isAlgebraicOverChart (θb Th : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (hιRinj : Function.Injective (Q.βb.comp Q.completionMap))
    (hagR : ∀ z : P.chart.R, θb (Q.βb (Q.completionMap z)) = Th (Q.βb (Q.completionMap z))) (x : SliceCompletionWithVariable Q.sliceChart)
    (hx : Q.IsAlgebraicOverChart (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField x)) : x ∈ derivationEqualizer θb Th := by
  have hinj : Function.Injective (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  have hRbC : CharZero (SliceCompletionWithVariable Q.sliceChart) := charZero_of_injective_algebraMap (algebraMap k (SliceCompletionWithVariable Q.sliceChart)).injective
  obtain ⟨Pol, hPol0, hPolx⟩ := hx
  have hp0 : Pol.map (Q.βb.comp Q.completionMap) ≠ 0 := (Polynomial.map_ne_zero_iff hιRinj).mpr hPol0
  have hpx : (Pol.map (Q.βb.comp Q.completionMap)).eval x = 0 := by
    apply hinj
    rw [map_zero, ← hPolx, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
  refine twistedDerivation_eq_of_isAlgebraic hinj (isTwistedDerivation_of_derivation_algebraMap θb) (isTwistedDerivation_of_derivation_algebraMap Th) x _ hp0 hpx (fun i => ?_)
  rw [Polynomial.coeff_map]
  exact hagR _

theorem mem_derivationEqualizer_of_isAlgebraic (θb Th : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (S : Subalgebra k (SliceCompletionWithVariable Q.sliceChart))
    (hS : S ≤ derivationEqualizer θb Th) (x : SliceCompletionWithVariable Q.sliceChart) (hx : IsAlgebraic S x) : x ∈ derivationEqualizer θb Th := by
  have hinj : Function.Injective (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  have hRbC : CharZero (SliceCompletionWithVariable Q.sliceChart) := charZero_of_injective_algebraMap (algebraMap k (SliceCompletionWithVariable Q.sliceChart)).injective
  obtain ⟨p, hp0, hpz⟩ := hx
  have hp'0 : p.map (S.val : S →+* SliceCompletionWithVariable Q.sliceChart) ≠ 0 := (Polynomial.map_ne_zero_iff Subtype.val_injective).mpr hp0
  have hp'z : (p.map (S.val : S →+* SliceCompletionWithVariable Q.sliceChart)).eval x = 0 := by
    rw [Polynomial.eval_map]
    rw [Polynomial.aeval_def] at hpz
    exact hpz
  refine twistedDerivation_eq_of_isAlgebraic hinj (isTwistedDerivation_of_derivation_algebraMap θb) (isTwistedDerivation_of_derivation_algebraMap Th) x _ hp'0 hp'z (fun i => ?_)
  rw [Polynomial.coeff_map]
  exact hS (p.coeff i).2

set_option maxHeartbeats 4000000 in

set_option synthInstance.maxHeartbeats 100000 in
theorem fieldTransport_eq_formula {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField}
    {κ' : IntermediateField k E} {R'E : Subalgebra k E} {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E}
    {tE : Fin Q.sliceChart.d → R'E} (hNC : Q.IsLiftedChart newF ttF κ' R'E ι yv tE) (halgv : ∀ v, Q.IsAlgebraicOverChart (newF v))
    (halgt : ∀ j, Q.IsAlgebraicOverChart (ttF j)) {dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)} (hdU : Q.IsSliceVariableDerivative dU)
    (θ : Derivation k E E) (hθ : θ ∈ P.chartFoliationLogDerivations) (θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
    (hθh : IsCompletionDerivationExtension P.chart Q.completionMap θ θh) (a : ChartCompletion P.chart) (m : ℕ) (b : Fin m → ChartCompletion P.chart) (θs : Fin m → Derivation k E E)
    (Ys : Fin m → Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
    (hs : ∀ j, θs j ∈ P.sliceTangentDerivations ∧ Ys j ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation ∧
      ∀ (z : P.chart.R) (h : θs j z ∈ P.chart.R), Ys j (Q.completionFlowMap (Q.completionMap z)) = Q.completionFlowMap (Q.completionMap ⟨θs j z, h⟩))
    (hdec : θh = a • Q.completedDerivation + ∑ j, b j • Ys j) (δ : Fin m → Derivation k Q.sliceAmbient Q.sliceAmbient)
    (hδ : ∀ j, P.RestrictsToSlice Q.sliceMap (θs j) (δ j)) (Ybu : Fin m → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)
    (hYbu : ∀ j, Q.IsMeromorphicContinuous (Ybu j) ∧ Ybu j (Q.βb Q.completedSliceElement) = 0 ∧
      ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δ j (Q.galoisTwist.symm z))) x → Ybu j (Q.completionInclusion (Q.sliceCompletionMap z)) = x)
    (θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (hθb : Q.IsMeromorphicContinuous θb) (hI : ∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))) :
    θb = (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb a) * (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))))⁻¹) •
        (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU +
      ∑ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (b j)) • Ybu j := by
  set Th := (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb a) * (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))))⁻¹) •
        (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU +
      ∑ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (b j)) • Ybu j with hTh
  set ιb := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField with hιb
  have hinj : Function.Injective ιb := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  obtain ⟨-, -, -, -, -, -, -, hcmpH, hincl, -, -, -⟩ := postHolds_components Q hQ
  obtain ⟨hRle, hιinj, hιR, hιy, hιt, hιimg, -, -, -, -, hιdense, -, -⟩ := hNC
  set m' := Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) with hm'
  have hm0 : ιb m' ≠ 0 := fun h => incl_sliceScaleMonomial_ne_zero Q hcmpH hincl (hinj (by rw [h, map_zero]))

  have hThβ : ∀ f : ChartCompletion P.chart, Th (Q.βb f) = ιb (Q.βb (θh f)) := by
    intro f
    have hc : ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) (Q.βb f) = ιb (dU (Q.βb f)) := rfl
    rw [hTh, Derivation.add_apply, Derivation.smul_apply, hc, derivation_sum_apply, dU_transport_eq Q hQ hdU f, hdec,
      Derivation.add_apply, Derivation.smul_apply, derivation_sum_apply, map_add Q.βb, map_sum Q.βb, RingHom.map_add ιb, RingHom.map_finsetSum ιb]
    have hY : ∀ j, ιb (Q.βb (b j)) * Ybu j (Q.βb f) = ιb (Q.βb ((b j • Ys j) f)) := by
      intro j
      rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_mul,
        restrictedFieldTransport_apply_transport Q hQ (θs j) (hs j).1 (Ys j) (hs j).2.1 (hs j).2.2 (δ j) (hδ j) (Ybu j) (hYbu j) f]
    simp only [Derivation.smul_apply, smul_eq_mul] at hY ⊢
    rw [Finset.sum_congr rfl (fun j _ => hY j)]
    congr 1
    rw [← hm', map_mul, _root_.mul_assoc, inv_mul_cancel_left₀ hm0, map_mul, map_mul]

  have hθR : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R := hθ.2.1
  have hagR : ∀ z : P.chart.R, θb (Q.βb (Q.completionMap z)) = Th (Q.βb (Q.completionMap z)) := by
    intro z
    rw [hThβ, hθh z (hθR z z.2)]
    have hz' : (z : E) ∈ R'E := hRle z.2
    obtain ⟨a1, b1, hb1, he, hab⟩ := hI ⟨z, hz'⟩
    have ht : θ z ∈ R'E := hRle (hθR z z.2)
    have hab' : a1 = ⟨θ z, ht⟩ * b1 := by
      apply Subtype.ext
      rw [eq_div_iff hb1] at he
      simp only [MulMemClass.coe_mul]
      exact he.symm
    have hb1' : ι b1 ≠ 0 := fun h => hb1 (by
      have : b1 = 0 := hιinj (by rw [h, map_zero])
      rw [this, ZeroMemClass.coe_zero])
    have hb1'' : ιb (ι b1) ≠ 0 := fun h => hb1' (hinj (by rw [h, map_zero]))
    rw [hab', map_mul, map_mul, hιR z hz', hιR ⟨θ z, hθR z z.2⟩ ht] at hab
    apply mul_left_cancel₀ hb1''
    rw [← hab, mul_comm]

  have hRbD : IsDomain (SliceCompletionWithVariable Q.sliceChart) := inferInstance
  have hRbC : CharZero (SliceCompletionWithVariable Q.sliceChart) := charZero_of_injective_algebraMap (algebraMap k (SliceCompletionWithVariable Q.sliceChart)).injective
  have h1 := isTwistedDerivation_of_derivation_algebraMap θb
  have h2 := isTwistedDerivation_of_derivation_algebraMap Th
  set A0 := derivationEqualizer θb Th with hA0
  have hιRinj : Function.Injective (Q.βb.comp Q.completionMap) := by
    intro z1 z2 h
    have e1 := hιR z1 (hRle z1.2)
    have e2 := hιR z2 (hRle z2.2)
    have : ι ⟨z1, hRle z1.2⟩ = ι ⟨z2, hRle z2.2⟩ := by rw [e1, e2]; exact h
    have := hιinj this
    exact Subtype.ext (congrArg (fun x : R'E => (x : E)) this)
  have hpolyR : ∀ x : SliceCompletionWithVariable Q.sliceChart, Q.IsAlgebraicOverChart (ιb x) → x ∈ A0 := fun x hx =>
    mem_derivationEqualizer_of_isAlgebraicOverChart Q θb Th hιRinj hagR x hx
  have hyA : ∀ v, ι (yv v) ∈ A0 := fun v => hpolyR _ (by rw [hιy v]; exact halgv v)
  have htA : ∀ j, ι (tE j) ∈ A0 := fun j => hpolyR _ (by rw [hιt j]; exact halgt j)
  have hadj : Algebra.adjoin k (Set.range (fun j => ι (tE j)) ∪ Set.range (fun v => ι (yv v))) ≤ A0 := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨j, rfl⟩ | ⟨v, rfl⟩)
    · exact htA j
    · exact hyA v
  have hall : ∀ z : R'E, θb (ι z) = Th (ι z) := fun z =>
    mem_derivationEqualizer_of_isAlgebraic Q θb Th _ hadj (ι z) ((hιimg (ι z)).mp ⟨z, rfl⟩)

  have hM1 : HasCommonDenominator θb := hasCommonDenominator_of_isMeromorphicContinuous Q hθb
  have a1 : HasCommonDenominator ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) := hasCommonDenominator_compDer dU
  have a2 : HasCommonDenominator ((ιb (Q.βb a) * (ιb m')⁻¹) • (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) :=
    a1.smul (ιb (Q.βb a) * (ιb m')⁻¹)
  have a3 : ∀ j, HasCommonDenominator (ιb (Q.βb (b j)) • Ybu j) := fun j => (hasCommonDenominator_of_isMeromorphicContinuous Q (hYbu j).1).smul (ιb (Q.βb (b j)))
  have a4 : HasCommonDenominator (∑ j, ιb (Q.βb (b j)) • Ybu j) := hasCommonDenominator_sum Finset.univ _ (fun j _ => a3 j)
  have hM2 : HasCommonDenominator Th := a2.add a4
  obtain ⟨G, hG, hGD⟩ := hM1.sub hM2
  have hzero := mvPowerSeries_derivation_eq_zero_of_dense (θb - Th) G hG hGD (Set.range ι)
    (fun f N => by obtain ⟨z, hz⟩ := hιdense f N; exact ⟨ι z, ⟨z, rfl⟩, hz⟩)
    (by rintro _ ⟨z, rfl⟩; rw [Derivation.sub_apply, hall z, sub_self])
  exact sub_eq_zero.mp hzero

end Foliation.AllRanks.Local.Slicing
