import Foliation.AllRanks.Local.Slicing.FieldTransportAlongCompletion

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

set_option maxHeartbeats 8000000 in

theorem fieldTransportExists_of_slice (h6 : SliceProperties k Ω) : FieldTransportExists k Ω := by
  intro n ρ E _ _ D P Q hQ xf xg tf tg al' yf yg fl gl hL
  refine ⟨0, fun N m _ _ xt xtt ttF yt atF newF hNP κ' R'E ι yv tE hNC θ hθ => ?_⟩
  obtain ⟨hP, -, hcmp, -, -, -, -, -, -, -, -, -⟩ := postHolds_components Q hQ
  have hRat := hP.1.isOfRationalType
  have hH : IsHenselizationAtOrigin P.chart.κ P.chart.R P.chart.vars := hRat.1.isHenselizationAtOrigin
  have hk : ∀ c ∈ P.chart.κ, c ∈ P.chart.R := hH.1
  have hθR : ∀ s ∈ P.chart.R, θ s ∈ P.chart.R := hθ.2.1
  set θh := chartCompletionDerivation P.chart hk hH hcmp hθR
  have hθh : IsCompletionDerivationExtension P.chart Q.completionMap θ θh := isCompletionDerivationExtension_chartCompletionDerivation hk hH hcmp hθR
  obtain ⟨Th, hThm, hThβ⟩ := exists_fieldTransport_completion Q hQ h6 θ hθ θh hθh
  refine ⟨Th, hThm, ?_⟩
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

theorem vectorFieldTransport_of_slice_spanEquality (h11 : LiftedParametersExist k Ω) (h6 : SliceProperties k Ω) (hS : TransportSpanEq k Ω) : VectorFieldTransportToCompletion k Ω :=
  vectorFieldTransport_of_spanEquality k Ω h11 (fieldTransportExists_of_slice k Ω h6) (restrictedFieldTransportExists k Ω) hS

end Foliation.AllRanks.Local.Slicing
