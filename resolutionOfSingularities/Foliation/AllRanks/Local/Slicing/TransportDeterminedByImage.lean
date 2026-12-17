import Foliation.AllRanks.Local.Slicing.MeromorphicFieldUniqueness

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem isLiftedChartFractionImage_unique {R'E : Subalgebra k E} {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} (hιinj : Function.Injective ι) {w : E}
    {x1 x2 : Q.ExtendedFractionField} (h1 : Q.IsLiftedChartFractionImage ι w x1) (h2 : Q.IsLiftedChartFractionImage ι w x2) : x1 = x2 := by
  obtain ⟨a, b, hb, hw, hab⟩ := h1
  obtain ⟨a', b', hb', hw', hab'⟩ := h2
  set ιb := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  have hinj : Function.Injective ιb := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  have hne : ∀ c : R'E, (c : E) ≠ 0 → ιb (ι c) ≠ 0 := fun c hc h => hc (by
    have : c = 0 := hιinj (hinj (by rw [h, map_zero, map_zero]))
    rw [this, ZeroMemClass.coe_zero])
  have e : a * b' = a' * b := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul]
    rw [hw] at hw'
    exact (div_eq_div_iff hb hb').mp hw'
  have e2 : ιb (ι a) * ιb (ι b') = ιb (ι a') * ιb (ι b) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, e]
  rw [hab, hab'] at e2
  have h0 := hne b hb
  have h0' := hne b' hb'
  apply mul_left_cancel₀ (mul_ne_zero h0 h0')
  linear_combination e2

theorem derivation_eq_of_isLiftedChartFractionImage {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField} {κ' : IntermediateField k E}
    {R'E : Subalgebra k E} {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E} {tE : Fin Q.sliceChart.d → R'E}
    (hNC : Q.IsLiftedChart newF ttF κ' R'E ι yv tE) (w : R'E → E) (D1 D2 : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)
    (h1 : HasCommonDenominator D1) (h2 : HasCommonDenominator D2) (hI1 : ∀ z : R'E, Q.IsLiftedChartFractionImage ι (w z) (D1 (ι z)))
    (hI2 : ∀ z : R'E, Q.IsLiftedChartFractionImage ι (w z) (D2 (ι z))) : D1 = D2 := by
  obtain ⟨-, hιinj, -, -, -, -, -, -, -, -, hιdense, -, -⟩ := hNC
  obtain ⟨G, hG, hGD⟩ := h1.sub h2
  have hzero := mvPowerSeries_derivation_eq_zero_of_dense (D1 - D2) G hG hGD (Set.range ι)
    (fun f N => by obtain ⟨z, hz⟩ := hιdense f N; exact ⟨ι z, ⟨z, rfl⟩, hz⟩)
    (by rintro _ ⟨z, rfl⟩; rw [Derivation.sub_apply, isLiftedChartFractionImage_unique Q hιinj (hI1 z) (hI2 z), sub_self])
  exact sub_eq_zero.mp hzero

set_option maxHeartbeats 8000000 in

theorem isLiftedChartFractionImage_of_fieldTransport_completion {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField}
    {κ' : IntermediateField k E} {R'E : Subalgebra k E} {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E}
    {tE : Fin Q.sliceChart.d → R'E} (hNC : Q.IsLiftedChart newF ttF κ' R'E ι yv tE) (θ : Derivation k E E) (hθ : θ ∈ P.chartFoliationLogDerivations)
    (θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)) (hθh : IsCompletionDerivationExtension P.chart Q.completionMap θ θh)
    (Th : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (hThβ : ∀ f, Th (Q.βb f) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (θh f))) :
    ∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (Th (ι z)) := by
  obtain ⟨hP, -, -, -, -, -, -, -, -, -, -, -⟩ := postHolds_components Q hQ
  have hRat := hP.1.isOfRationalType
  have hθR : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R := hθ.2.1
  obtain ⟨hRle, hιinj, hιR, -, -, -, hkR, -, ⟨hle, hfin⟩, hens, -, -, -⟩ := hNC
  have halg : Algebra.IsAlgebraic D.K E := hP.1.satisfiesConditionsWithoutDensity.isAlgebraic
  have hAR : ∀ a ∈ D.A, a ∈ P.chart.R := fun a ha => hRat.1.A_subset_R ⟨a, ha⟩

  set L' := IntermediateField.adjoin k (R'E : Set E) with hL'
  have hRL : ∀ x ∈ R'E, x ∈ L' := fun x hx => IntermediateField.subset_adjoin k _ hx
  have hK0 : D.K ≤ derivationPreimageSubfield θ L' L'.toSubalgebra (fun x hx => hx) := by
    intro x hx
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hP.1.satisfiesConditionsWithoutDensity.K_eq_fractions x hx
    have hmemA : ∀ y ∈ D.A, y ∈ derivationPreimageSubfield θ L' L'.toSubalgebra (fun x hx => hx) := fun y hy =>
      ⟨hRL _ (hRle (hAR y hy)), hRL _ (hRle (hθR y (hAR y hy)))⟩
    exact div_mem (hmemA a ha) (hmemA b hb)
  have hθL : ∀ z ∈ L', θ z ∈ L' := fun z hz =>
    derivation_mem_of_isAlgebraic_subfield θ L' L'.toSubalgebra (fun x hx => hx) D.K hK0 z hz (halg.isAlgebraic z)

  obtain ⟨h', hh'R, hh'0, hh'⟩ := exists_common_denominator R'E
    (Sum.elim (fun v : Q.LiftedChartVars => θ (yv v)) (fun j : Fin Q.sliceChart.d => θ (tE j)))
    (fun i => by
      cases i with
      | inl v => exact exists_den_of_mem_adjoin R'E (hθL _ (hRL _ (yv v).2))
      | inr j => exact exists_den_of_mem_adjoin R'E (hθL _ (hRL _ (tE j).2)))
  set Δ : Derivation k E E := h' • θ
  have hΔ : ∀ w, Δ w = h' * θ w := fun w => rfl
  have hκ : ∀ c ∈ κ', Δ c ∈ R'E := by
    intro c hc
    refine derivation_mem_of_isAlgebraic_subfield Δ κ' R'E hkR (IntermediateField.adjoin k (Set.range (fun j => ((tE j : R'E) : E)))) ?_ c hc ?_
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact ⟨hle (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩), by rw [hΔ]; exact hh' (.inr j)⟩
    · have hc' : c ∈ IntermediateField.extendScalars hle := hc
      have hi : IsIntegral (IntermediateField.adjoin k (Set.range (fun j => ((tE j : R'E) : E))))
          (⟨c, hc'⟩ : IntermediateField.extendScalars hle) := IsIntegral.of_finite _ _
      exact (hi.map (IsScalarTower.toAlgHom (IntermediateField.adjoin k (Set.range (fun j => ((tE j : R'E) : E))))
        (IntermediateField.extendScalars hle) E)).isAlgebraic
  have hΔR : ∀ z ∈ R'E, Δ z ∈ R'E := derivation_mem_of_isHenselizationAtOrigin κ' R'E yv hens Δ hκ (fun v => hh' (.inl v))

  set ιb := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField with hιb
  have hinjb : Function.Injective ιb := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
  set φ : R'E →+* Q.ExtendedFractionField := ιb.comp ι.toRingHom with hφ
  have hφinj : Function.Injective φ := hinjb.comp hιinj
  set hh : R'E := ⟨h', hh'R⟩
  let D1 : R'E → Q.ExtendedFractionField := fun z => ιb (ι hh) * Th (ι z)
  let D2 : R'E → Q.ExtendedFractionField := fun z => ιb (ι ⟨Δ z, hΔR z z.2⟩)
  have hιadd (x y : R'E) : ι (x + y) = ι x + ι y := ι.toRingHom.map_add x y
  have hιmul (x y : R'E) : ι (x * y) = ι x * ι y := ι.toRingHom.map_mul x y
  have hιr : ∀ w, ι.toRingHom w = ι w := fun w => rfl
  have h1 : IsTwistedDerivation φ D1 := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [D1, hιadd, Derivation.map_add, _root_.mul_add]
    · simp only [D1, map_mul, Derivation.leibniz, Algebra.smul_def, φ, RingHom.comp_apply, hιr, ← hιb]
      ring
  have h2 : IsTwistedDerivation φ D2 := by
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [D2]
      rw [← ιb.map_add, ← hιadd]
      congr 2
      apply Subtype.ext
      simp only [Subalgebra.coe_add, Derivation.map_add]
    · have e : (⟨Δ (x * y : R'E), hΔR _ (x * y).2⟩ : R'E) = x * ⟨Δ y, hΔR y y.2⟩ + y * ⟨Δ x, hΔR x x.2⟩ := by
        apply Subtype.ext
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
        rw [hΔ, hΔ, hΔ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        ring
      simp only [D2, φ, RingHom.comp_apply, hιr]
      rw [e]
      simp only [ιb.map_add, ιb.map_mul, hιadd, hιmul]

  have hagR : ∀ z : R'E, (z : E) ∈ P.chart.R → D1 z = D2 z := by
    intro z hz
    have e1 : ι z = Q.βb (Q.completionMap ⟨z, hz⟩) := hιR ⟨z, hz⟩ z.2
    have hθz : θ z ∈ P.chart.R := hθR z hz
    have e2 : ι ⟨θ z, hRle hθz⟩ = Q.βb (Q.completionMap ⟨θ z, hθz⟩) := hιR ⟨θ z, hθz⟩ (hRle hθz)
    simp only [D1, D2]
    rw [e1, hThβ, hθh ⟨z, hz⟩ hθz, ← e2, ← map_mul, ← map_mul]
    congr 2
  have hcz : CharZero R'E := charZero_of_injective_algebraMap (algebraMap k R'E).injective
  intro z
  obtain ⟨q, hq0, hqz, hqc⟩ := exists_polynomial_chartCoeffs hP R'E hRle z
  have key : D1 z = D2 z := twistedDerivation_eq_of_isAlgebraic hφinj h1 h2 z q hq0 hqz (fun i => hagR _ (hqc i))
  refine ⟨⟨Δ z, hΔR z z.2⟩, hh, hh'0, ?_, ?_⟩
  · show θ z = Δ z / h'
    rw [hΔ]; field_simp
  · exact key.symm

end Foliation.AllRanks.Local.Slicing
