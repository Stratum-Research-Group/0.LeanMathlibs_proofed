import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartFractionsAndComponentEquations
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight adjoinInverse)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}
  {C₁ C₂ : TiltChart TD ek} {R : Subalgebra kb TD.Kb} {T : R}

noncomputable def primeUnder (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] : Ideal TD.AA :=
  Ideal.comap (chartAlgebraToQuotient H) (IsLocalRing.maximalIdeal _)

theorem primeUnder_isPrime (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] : (primeUnder H).IsPrime :=
  Ideal.comap_isPrime _ _

theorem not_mem_primeUnder_of_isUnit (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] {a : TD.AA} (h : IsUnit (chartAlgebraToQuotient H a)) :
    a ∉ primeUnder H := fun h' => (IsLocalRing.mem_maximalIdeal _).1 h' h

theorem embedding_mem_localizationAt_primeUnder (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) :
    ∀ a ∈ C.zc.A, TD.ι a ∈ localizationAt TD.AA (primeUnder H) := by
  intro a ha
  obtain ⟨m, a', e⟩ := exists_pow_mul_eq_of_away (isLocalizedDoubleChart C).hg C.hR ⟨_, embedding_mem_affineRing C ⟨a, ha⟩⟩
  have hg : C.g ^ m ∉ primeUnder H := not_mem_primeUnder_of_isUnit H (by rw [map_pow]; exact (isUnit_chartAlgebraToQuotient_denominator H hC).pow m)
  refine (mem_localizationAt_iff (primeUnder_isPrime H)).2 ⟨a', C.g ^ m, hg, ?_⟩
  rw [← e]; push_cast; field_simp [pow_ne_zero m C.g_ne]

theorem exists_pullback_localizationAt_eq_span_monomial (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) :
    ∃ R₀ : Subalgebra Λ KV, (∀ x ∈ R₀, TD.ι x ∈ localizationAt TD.AA (primeUnder H)) ∧
      pullback TD.T.F.X TD.T.F.π (localizationAt TD.AA (primeUnder H)) =
        spanIn (localizationAt TD.AA (primeUnder H)) (TD.ι '' spanIn R₀ {chartElement C.zc (∏ i, C.zc.xA i ^ C.zc.C.α i)}) := by
  obtain ⟨-, -, -, -, -, -, -, -, h8, -, -, -, -, h15, -⟩ := TD.clauses
  obtain ⟨R₀, hR₀, h1, h2⟩ := exists_mem_spec_dominated_by_localizationAt C.zc.A TD.ι (primeUnder_isPrime H) (embedding_mem_localizationAt_primeUnder H C hC)
  refine ⟨R₀, h1, ?_⟩
  have hRs : localizationAt TD.AA (primeUnder H) ∈ TD.T.F.X := by rw [h15]; exact ⟨primeUnder H, primeUnder_isPrime H, rfl⟩
  rw [h8 _ hRs R₀ (C.zc.sub hR₀) h1 h2, C.zc.pi R₀ hR₀]

theorem exists_monomial_eq_mul_unit (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] : ∃ s₁ d₁,
    IsUnit (torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le (ofChartAlgebra p C₁.zc C₁.P.J C₁.P.numUnmatched d₁)) ∧
    chartElement C₂.zc (∏ i, C₂.zc.xA i ^ C₂.zc.C.α i) * chartElement C₁.zc d₁ = chartElement C₁.zc (∏ i, C₁.zc.xA i ^ C₁.zc.C.α i) * chartElement C₁.zc s₁ := by
  set π₁ := chartElement C₁.zc (∏ i, C₁.zc.xA i ^ C₁.zc.C.α i)
  set π₂ := chartElement C₂.zc (∏ i, C₂.zc.xA i ^ C₂.zc.C.α i)
  obtain ⟨R₁, h11, e1⟩ := exists_pullback_localizationAt_eq_span_monomial H C₁ H.tiltAffineRing_left_le
  obtain ⟨R₂, -, e2⟩ := exists_pullback_localizationAt_eq_span_monomial H C₂ H.tiltAffineRing_right_le
  have hmem : TD.ι π₂ ∈ spanIn (localizationAt TD.AA (primeUnder H)) (TD.ι '' spanIn R₂ {π₂}) :=
    Submodule.subset_span ⟨π₂, Submodule.subset_span rfl, rfl⟩
  rw [← e2, e1] at hmem
  have hsub : spanIn (localizationAt TD.AA (primeUnder H)) (TD.ι '' spanIn R₁ {π₁}) ⊆ spanIn (localizationAt TD.AA (primeUnder H)) {TD.ι π₁} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine Submodule.mem_span_singleton.2 ⟨⟨TD.ι r, h11 r r.2⟩, ?_⟩
    simp [Subalgebra.smul_def, map_mul]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsub hmem)
  obtain ⟨a, b, hb, ec⟩ := (mem_localizationAt_iff (primeUnder_isPrime H)).1 c.2
  have hc' : (c : TD.Kh) * TD.ι π₁ = TD.ι π₂ := by rw [← hc, Subalgebra.smul_def]; rfl
  have hb0 : (b : TD.Kh) ≠ 0 := coe_ne_zero_of_not_mem hb
  have key : TD.ι π₂ * b = a * TD.ι π₁ := by rw [← hc', ec]; field_simp
  by_cases h0 : π₁ = 0
  · have h2 : π₂ = 0 := by
      have : TD.ι π₂ = 0 := by
        have := key; rw [h0, map_zero, mul_zero] at this; exact (mul_eq_zero.1 this).resolve_right hb0
      exact (map_eq_zero_iff _ TD.ι.toRingHom.injective).1 this
    refine ⟨0, 1, ?_, by rw [h2, h0]; ring⟩
    rw [torsorAlgebraToResidueQuotient_ofChartAlgebra H C₁ H.tiltAffineRing_left_le (affineRing_left_le_commonLocalization C₁ C₂), map_one, map_one]; exact isUnit_one
  · have hAC : TD.AA ≤ C₁.D.R := le_of_eq_away C₁.hR
    have hu : IsUnit (awayProductToQuotient H ⟨b, affineRing_left_le_commonLocalization C₁ C₂ (hAC b.2)⟩) := by
      have := awayProductToQuotient_chartAlgebra H b
      rw [show (⟨b, affineRing_left_le_commonLocalization C₁ C₂ (hAC b.2)⟩ : commonLocalization C₁ C₂) = ⟨b, chartAlgebra_le_commonLocalization C₁ C₂ b.2⟩ from rfl, this]
      by_contra hn
      exact hb ((IsLocalRing.mem_maximalIdeal _).2 hn)
    obtain ⟨s, d, hud, e⟩ := exists_mul_eq_of_embedding_mul_eq_of_isUnit H C₁ (affineRing_left_le_commonLocalization C₁ C₂) (π₂ / π₁) a b (hAC a.2) (hAC b.2) hu
      (by rw [map_div₀, div_mul_eq_mul_div, key]; field_simp [(map_ne_zero TD.ι).2 h0])
    refine ⟨s, d, by rw [torsorAlgebraToResidueQuotient_ofChartAlgebra H C₁ H.tiltAffineRing_left_le (affineRing_left_le_commonLocalization C₁ C₂)]; exact hud, ?_⟩
    rw [← e]; field_simp

theorem defineSamePoint_torsorAlgebraToResidueQuotient (H : TwoChartsAtPoint C₁ C₂ R T) :
    DefineSamePoint C₁.zc C₂.zc C₁.P.J C₂.P.J C₁.P.componentLabel C₂.P.componentLabel (torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le) (torsorAlgebraToResidueQuotient H C₂ H.tiltAffineRing_right_le) := by
  by_cases hTu : IsUnit T
  · haveI : Subsingleton (R ⧸ Ideal.span {T}) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hTu)
    exact ⟨torsorAlgebraToResidueQuotient_ofSubalgebra_mul_eq H, torsorAlgebraToResidueQuotient_label_mul_eq H, fun _ => ⟨0, 0, isUnit_of_subsingleton _, by simp [chartElement]⟩,
      fun _ => ⟨0, 0, isUnit_of_subsingleton _, by simp [chartElement]⟩,
      fun _ => ⟨0, 0, isUnit_of_subsingleton _, isUnit_of_subsingleton _, by simp [chartElement]⟩,
      ⟨0, 0, isUnit_of_subsingleton _, by simp [chartElement]⟩⟩
  · haveI : IsLocalRing R := isLocalRing_of_mem_spec H.h1
    haveI : Nontrivial (R ⧸ Ideal.span {T}) :=
      Ideal.Quotient.nontrivial_iff.2 (by rwa [Ne, Ideal.span_singleton_eq_top])
    haveI : IsLocalRing (R ⧸ Ideal.span {T}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    exact ⟨torsorAlgebraToResidueQuotient_ofSubalgebra_mul_eq H, torsorAlgebraToResidueQuotient_label_mul_eq H, exists_firstChart_fraction_of_secondChart H, exists_secondChart_fraction_of_firstChart H, exists_componentEquation_eq_mul_unit H, exists_monomial_eq_mul_unit H⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization
