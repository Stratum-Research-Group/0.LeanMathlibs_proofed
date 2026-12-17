import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.ValuationUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.PrincipalOpensBasisOfFiniteGeneration
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace TiltIntegrality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_eq_algebraMap_of_fractionNorm_le_one (V : PerfectCompleteValuation p O) (c : FractionRing O) (h : fractionNorm V c ≤ 1) :
    ∃ o : O, c = algebraMap O (FractionRing O) o := by
  have hs := IsLocalization.sec_spec (nonZeroDivisors O) c
  set a := (IsLocalization.sec (nonZeroDivisors O) c).1
  set b := (IsLocalization.sec (nonZeroDivisors O) c).2
  have := nontrivial_of_perfectCompleteValuation V
  have hb0 : (b : O) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hvb : V.v (b : O) ≠ 0 := fun h => hb0 (V.eq_zero _ h)
  have hle : V.v a ≤ V.v (b : O) := by
    have h' : V.v a / V.v (b : O) ≤ 1 := h
    rwa [div_le_one (pos_iff_ne_zero.2 hvb)] at h'
  obtain ⟨o, ho⟩ := V.dvd_of_le a b hle
  refine ⟨o, ?_⟩
  have hu : IsUnit (algebraMap O (FractionRing O) (b : O)) := IsLocalization.map_units (FractionRing O) b
  apply hu.mul_right_cancel
  rw [hs, ho, map_mul, mul_comm]

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} {t : Fin m → Λ} {V : PerfectCompleteValuation p O}
  {P : UntiltPoint V Λ K t} {w : LocalSeminorm Λ K} {R : Subalgebra Λ K}

theorem isUntiltIntegral_of_mem_center (hw : P.LiesOver w) (hC : w.IsCentredAt R) {f : K} (hf : f ∈ R) : IsUntiltIntegral P f := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hfP : f ∈ P.R := hw.1 ▸ hC.1 hf
  have hv : P.seminorm f ≤ 1 := (hw.2 f) ▸ (hC.2 f hf).1
  rw [UntiltPoint.seminorm, dif_pos hfP] at hv
  obtain ⟨b, hb⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_le_one_iff V P.ξ hN P.dist _).1 (by exact_mod_cast hv)
  exact ⟨hfP, b, hb.symm⟩

theorem isUnitIn_of_isUntiltIntegral_inv (hw : P.LiesOver w) (hC : w.IsCentredAt R) {x : K} (hx : x ∈ R) (hx0 : x ≠ 0)
    (hg : IsUntiltIntegral P x⁻¹) : IsUnitIn R x := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  by_contra hn
  have hlt : P.seminorm x < 1 := (hw.2 x) ▸ ((hC.2 x hx).2.2 hn)
  obtain ⟨hxP, a, ha⟩ := isUntiltIntegral_of_mem_center hw hC hx
  obtain ⟨hiP, b, hb⟩ := hg
  have hprod : (⟨x, hxP⟩ : P.R) * ⟨x⁻¹, hiP⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
  have h2 := congrArg P.η hprod
  rw [map_mul, map_one, ha, hb, ← map_mul] at h2
  have hab : a * b = 1 := IsFractionRing.injective _ _ (h2.trans (map_one _).symm)
  have h3 := congrArg (untiltRingNorm V P.ξ) hab
  rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul V P.ξ hN P.dist, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_one V P.ξ hN P.dist] at h3
  rw [UntiltPoint.seminorm, dif_pos hxP, ha, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltFieldNorm_algebraMap V P.ξ hN P.dist] at hlt
  have hlt' : untiltRingNorm V P.ξ a < 1 := by exact_mod_cast hlt
  have hb1 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_le_one V P.ξ hN P.dist b
  have : untiltRingNorm V P.ξ a * untiltRingNorm V P.ξ b < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right zero_le hb1) hlt'
  rw [h3] at this
  exact lt_irrefl _ this
end

section
variable {κ Kb : Type u} [CommRing κ] [Field Kb] [Algebra κ Kb] {V : PerfectCompleteValuation p O}
  {τP : TiltPoint V κ Kb} {w : LocalSeminorm κ Kb} {R : Subalgebra κ Kb}

theorem isTiltIntegral_of_mem_center (hw : τP.LiesOver w) (hC : w.IsCentredAt R) {f : Kb} (hf : f ∈ R) : IsTiltIntegral τP f := by
  have hfP : f ∈ τP.R := hw.1 ▸ hC.1 hf
  have hv : τP.seminorm f ≤ 1 := (hw.2 f) ▸ (hC.2 f hf).1
  rw [TiltPoint.seminorm, dif_pos hfP] at hv
  obtain ⟨b, hb⟩ := exists_eq_algebraMap_of_fractionNorm_le_one V _ (by exact_mod_cast hv)
  exact ⟨hfP, b, hb⟩

theorem isUnitIn_of_isTiltIntegral_inv (hw : τP.LiesOver w) (hC : w.IsCentredAt R) {x : Kb} (hx : x ∈ R) (hx0 : x ≠ 0)
    (hg : IsTiltIntegral τP x⁻¹) : IsUnitIn R x := by
  by_contra hn
  have hlt : τP.seminorm x < 1 := (hw.2 x) ▸ ((hC.2 x hx).2.2 hn)
  obtain ⟨hxP, a, ha⟩ := isTiltIntegral_of_mem_center hw hC hx
  obtain ⟨hiP, b, hb⟩ := hg
  have hprod : (⟨x, hxP⟩ : τP.R) * ⟨x⁻¹, hiP⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
  have h2 := congrArg τP.η hprod
  rw [map_mul, map_one, ha, hb, ← map_mul] at h2
  have hab : a * b = 1 := IsFractionRing.injective _ _ (h2.trans (map_one _).symm)
  have h3 := congrArg V.v hab
  rw [map_mul, map_one] at h3
  rw [TiltPoint.seminorm, dif_pos hxP, ha, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap V] at hlt
  have hlt' : V.v a < 1 := by exact_mod_cast hlt
  have : V.v a * V.v b < 1 := lt_of_le_of_lt (mul_le_of_le_one_right zero_le (V.le_one b)) hlt'
  rw [h3] at this
  exact lt_irrefl _ this
end

theorem isUnitIn_of_mem_span_singleton {k L : Type u} [CommRing k] [Field L] [Algebra k L] {A R : Subalgebra k L} (hAR : A ≤ R)
    {x y : A} (hxy : x ∈ Ideal.span {y}) (hu : IsUnitIn R (x : L)) : IsUnitIn R (y : L) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hxy
  obtain ⟨-, h0, hinv⟩ := hu
  have hy0 : (y : L) ≠ 0 := fun h => h0 (by push_cast; rw [h, mul_zero])
  refine ⟨hAR y.2, hy0, ?_⟩
  have : ((y : L))⁻¹ = (c : L) * ((c * y : A) : L)⁻¹ := by
    push_cast
    have hc0 : (c : L) ≠ 0 := fun h => h0 (by push_cast; rw [h, zero_mul])
    field_simp
  rw [this]; exact R.mul_mem (hAR c.2) hinv

section
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb]
  {m : ℕ} {t : Fin m → Λ} {V : PerfectCompleteValuation p O} {jj r : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety κ Kb jj)
  (AA : Subalgebra Λ K) (AAb : Subalgebra κ Kb) (α : Fin r → ℕ) (X : Fin r → AA) (Xb : Fin r → AAb)
  (eκ : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i})

theorem existsBasicOpenAtCenters_of_isDoubleChartOfTilt (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (hAc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA) (hAbc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AAb)
    (hFX : F.X = spec AA) (hFbX : Fb.X = spec AAb) (hT : IsDoubleChartOfTilt AA AAb α X Xb eκ D) :
    HasCompatibleBasicOpenAtCenters V t F Fb AA AAb α X Xb eκ D := by
  intro P τP hc O' Ob R Rb hO hOb hR hRb hRO hRbO
  obtain ⟨⟨g₀, hb₀, hg00, hhb00, hDR, hDRb, -⟩, -, hπ, hπb, he1, -⟩ := hT
  obtain ⟨hRX, w, hPw, hwC⟩ := hR
  obtain ⟨hRbX, wb, hτw, hwbC⟩ := hRb
  rw [hFX] at hRX hO
  rw [hFbX] at hRbX hOb
  have hAR : AA ≤ R := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.le_of_mem_spec hRX
  have hAbR : AAb ≤ Rb := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.le_of_mem_spec hRbX
  have hADR : AA ≤ D.R := by rw [hDR]; exact fun a ha => mem_adjoinInverse_of_mem _ _ ha
  have hAbDR : AAb ≤ D.Rb := by rw [hDRb]; exact fun a ha => mem_adjoinInverse_of_mem _ _ ha
  have hπlt : τP.seminorm ((D.πRb : D.Rb) : Kb) < 1 := by
    obtain ⟨j, τ, hj, hτ, -⟩ := hc; exact (seminorm_tiltUniformizer_pos_and_lt_one hτ).2
  have hPlt : P.seminorm ((D.πR : D.R) : K) < 1 := by rw [valuationUniformizerEq V Λ K κ Kb t D P τP hc]; exact hπlt
  have hXn : ¬ IsUnitIn R ((∏ i, X i ^ α i : AA) : K) := by
    have hmem : ((∏ i, X i ^ α i : AA) : K) ∈ R := hAR (∏ i, X i ^ α i).2
    refine (hwC.2 _ hmem).2.1 ?_
    rw [hPw.2]; push_cast; rw [← hπ]; exact hPlt
  have hXbn : ¬ IsUnitIn Rb ((∏ i, Xb i ^ α i : AAb) : Kb) := by
    have hmem : ((∏ i, Xb i ^ α i : AAb) : Kb) ∈ Rb := hAbR (∏ i, Xb i ^ α i).2
    refine (hwbC.2 _ hmem).2.1 ?_
    rw [hτw.2]; push_cast; rw [← hπb]; exact hπlt
  have corr : ∀ (x : AA) (y : AAb), eκ (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y → (x : K) ≠ 0 →
      (y : Kb) ≠ 0 → (IsUnitIn R (x : K) ↔ IsUnitIn Rb (y : Kb)) := by
    intro x y hxy hx0 hy0
    have hxD : (x : K) ∈ D.R := hADR x.2
    have hyD : (y : Kb) ∈ D.Rb := hAbDR y.2
    have htr := isUntiltIntegral_inv_iff_isTiltIntegral_inv D hc ⟨_, hxD⟩ ⟨_, hyD⟩ (he1 x y ⟨_, hxD⟩ ⟨_, hyD⟩ hxy rfl rfl) hx0 hy0
    constructor
    · intro hu
      exact isUnitIn_of_isTiltIntegral_inv hτw hwbC (hAbR y.2) hy0 (htr.1 (isUntiltIntegral_of_mem_center hPw hwC hu.2.2))
    · intro hu
      exact isUnitIn_of_isUntiltIntegral_inv hPw hwC (hAR x.2) hx0 (htr.2 (isTiltIntegral_of_mem_center hτw hwbC hu.2.2))
  obtain ⟨g₁, hg₁A, hg₁0, hg₁R, hg₁O⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.principalOpensFormBasis Λ K AA O' R hAc hO hRO
  obtain ⟨h₁, hh₁A, hh₁0, hh₁R, hh₁O⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.principalOpensFormBasis κ Kb AAb Ob Rb hAbc hOb hRbO
  have hg₁u : IsUnitIn R g₁ := ⟨hAR hg₁A, hg₁0, hg₁R⟩
  have hh₁u : IsUnitIn Rb h₁ := ⟨hAbR hh₁A, hh₁0, hh₁R⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eκ.symm (Ideal.Quotient.mk _ (⟨h₁, hh₁A⟩ : AAb)))
  obtain ⟨b₁, hb₁⟩ := Ideal.Quotient.mk_surjective (eκ (Ideal.Quotient.mk _ (⟨g₁, hg₁A⟩ : AA)))
  have hea : eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (⟨h₁, hh₁A⟩ : AAb) := by
    rw [ha]; exact eκ.apply_symm_apply _
  have ha0 : (a : K) ≠ 0 := by
    intro h
    have : a = 0 := Subtype.ext h
    rw [this, map_zero, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hea
    exact hXbn (isUnitIn_of_mem_span_singleton hAbR hea hh₁u)
  have hb₁0 : (b₁ : Kb) ≠ 0 := by
    intro h
    have : b₁ = 0 := Subtype.ext h
    rw [this, map_zero, eq_comm, map_eq_zero_iff _ eκ.injective, Ideal.Quotient.eq_zero_iff_mem] at hb₁
    exact hXn (isUnitIn_of_mem_span_singleton hAR hb₁ hg₁u)
  have hau : IsUnitIn R (a : K) := (corr a ⟨h₁, hh₁A⟩ hea ha0 hh₁0).2 hh₁u
  have hb₁u : IsUnitIn Rb (b₁ : Kb) := (corr ⟨g₁, hg₁A⟩ b₁ hb₁.symm hg₁0 hb₁0).1 hg₁u
  refine ⟨⟨g₁, hg₁A⟩ * a, b₁ * ⟨h₁, hh₁A⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · push_cast; exact mul_ne_zero hg₁0 ha0
  · push_cast; exact mul_ne_zero hb₁0 hh₁0
  · rw [map_mul, map_mul, map_mul, hea, ← hb₁]
  · intro R' hR'
    have hgD : ((⟨g₁, hg₁A⟩ * a : AA) : K) ∈ D.R := hADR (⟨g₁, hg₁A⟩ * a).2
    obtain ⟨hR'D, hu'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.mem_spec_and_isUnitIn_of_mem_spec_adjoinInverse hgD (by push_cast; exact mul_ne_zero hg₁0 ha0) hR'
    rw [hDR] at hR'D
    obtain ⟨hR'A, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.mem_spec_and_isUnitIn_of_mem_spec_adjoinInverse g₀.2 hg00 hR'D
    have hAR' := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.le_of_mem_spec hR'A
    refine hg₁O (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.mem_spec_adjoinInverse_of_isUnitIn hR'A ⟨hAR' hg₁A, hg₁0, ?_⟩)
    have e : g₁⁻¹ = (a : K) * (((⟨g₁, hg₁A⟩ * a : AA) : K))⁻¹ := by push_cast; field_simp
    rw [e]; exact R'.mul_mem (hAR' a.2) hu'.2.2
  · intro R' hR'
    have hgD : ((b₁ * ⟨h₁, hh₁A⟩ : AAb) : Kb) ∈ D.Rb := hAbDR (b₁ * ⟨h₁, hh₁A⟩).2
    obtain ⟨hR'D, hu'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.mem_spec_and_isUnitIn_of_mem_spec_adjoinInverse hgD (by push_cast; exact mul_ne_zero hb₁0 hh₁0) hR'
    rw [hDRb] at hR'D
    obtain ⟨hR'A, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.mem_spec_and_isUnitIn_of_mem_spec_adjoinInverse hb₀.2 hhb00 hR'D
    have hAR' := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.le_of_mem_spec hR'A
    refine hh₁O (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.mem_spec_adjoinInverse_of_isUnitIn hR'A ⟨hAR' hh₁A, hh₁0, ?_⟩)
    have e : h₁⁻¹ = (b₁ : Kb) * (((b₁ * ⟨h₁, hh₁A⟩ : AAb) : Kb))⁻¹ := by push_cast; field_simp
    rw [e]; exact R'.mul_mem (hAR' b₁.2) hu'.2.2
  · have hgu : IsUnitIn R (((⟨g₁, hg₁A⟩ * a : AA) : K)) := by
      refine ⟨hAR (⟨g₁, hg₁A⟩ * a).2, by push_cast; exact mul_ne_zero hg₁0 ha0, ?_⟩
      push_cast; rw [mul_inv]; exact R.mul_mem hg₁R hau.2.2
    exact exists_eval_mem_range_of_isUntiltIntegral (isUntiltIntegral_of_mem_center hPw hwC hgu.2.2)
end

end TiltIntegrality
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
