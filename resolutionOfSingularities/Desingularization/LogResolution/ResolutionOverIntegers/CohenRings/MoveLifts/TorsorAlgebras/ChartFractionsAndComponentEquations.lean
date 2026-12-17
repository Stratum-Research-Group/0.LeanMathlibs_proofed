import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.UnitDenominatorRepresentation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight adjoinInverse)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}
  {C₁ C₂ : TiltChart TD ek} {R : Subalgebra kb TD.Kb} {T : R}

theorem isUnit_of_eq_div_of_not_mem {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} {P : Ideal A}
    (hP : P.IsPrime) (x : localizationAt A P) (a b : A) (hb : b ∉ P) (ha : a ∉ P) (e : (x : K) = a / b) : IsUnit x := by
  have hinv : (b : K) / a ∈ localizationAt A P := (mem_localizationAt_iff hP).2 ⟨b, a, ha, rfl⟩
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, e]
  field_simp [coe_ne_zero_of_not_mem ha, coe_ne_zero_of_not_mem hb]

theorem isLocalRing_of_mem_spec {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A R : Subalgebra k K}
    (h : R ∈ spec A) : IsLocalRing R := by
  obtain ⟨P, hP, rfl⟩ := h
  have num : ∀ x : localizationAt A P, ¬ IsUnit x → ∃ a b : A, b ∉ P ∧ a ∈ P ∧ (x : K) = a / b := fun x hx => by
    obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hP).1 x.2
    by_cases ha : a ∈ P
    · exact ⟨a, b, hb, ha, e⟩
    · exact (hx (isUnit_of_eq_div_of_not_mem hP x a b hb ha e)).elim
  refine IsLocalRing.of_nonunits_add (fun x y hx hy hxy => ?_)
  obtain ⟨a, b, hb, ha, ex⟩ := num x hx
  obtain ⟨a', b', hb', ha', ey⟩ := num y hy
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hxy
  obtain ⟨c, e, he, ez⟩ := (mem_localizationAt_iff hP).1 z.2
  have hK := congrArg (fun t : localizationAt A P => (t : K)) hz
  simp only [MulMemClass.coe_mul, AddMemClass.coe_add, OneMemClass.coe_one, ex, ey, ez] at hK
  have key : (a * b' + a' * b) * c = b * b' * e := Subtype.ext (by
    push_cast
    field_simp [coe_ne_zero_of_not_mem hb, coe_ne_zero_of_not_mem hb', coe_ne_zero_of_not_mem he] at hK
    linear_combination hK)
  have h1 : b * b' * e ∈ P := key ▸ P.mul_mem_right _ (P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ ha'))
  rcases hP.mem_or_mem h1 with h2 | h2
  · rcases hP.mem_or_mem h2 with h3 | h3
    · exact hb h3
    · exact hb' h3
  · exact he h2

theorem torsorAlgebraToResidueQuotient_ofChartAlgebra (H : TwoChartsAtPoint C₁ C₂ R T) (C : TiltChart TD ek) (hC : C.D.Rb ≤ R) (hle : C.D.R ≤ commonLocalization C₁ C₂) (s : C.zc.A) :
    torsorAlgebraToResidueQuotient H C hC (ofChartAlgebra p C.zc C.P.J C.P.numUnmatched s) = awayProductToQuotient H (chartSubalgebraEmbedding C hle s) := by
  rw [torsorAlgebraToResidueQuotient_ofSubalgebra H C hC hle]; rfl

theorem isUnit_awayProductToQuotient_denominator_pow (H : TwoChartsAtPoint C₁ C₂ R T) {C : TiltChart TD ek} (hC : C.D.Rb ≤ R) (m : ℕ) :
    IsUnit (awayProductToQuotient H ⟨(C.g : TD.Kh) ^ m, chartAlgebra_le_commonLocalization C₁ C₂ (pow_mem C.g.2 m)⟩) := by
  have e : (⟨(C.g : TD.Kh) ^ m, chartAlgebra_le_commonLocalization C₁ C₂ (pow_mem C.g.2 m)⟩ : commonLocalization C₁ C₂) = ⟨C.g, chartAlgebra_le_commonLocalization C₁ C₂ C.g.2⟩ ^ m :=
    Subtype.ext (by push_cast; rfl)
  rw [e, map_pow, awayProductToQuotient_chartAlgebra]; exact (isUnit_chartAlgebraToQuotient_denominator H hC).pow m

theorem exists_mul_eq_of_embedding_eq_mul (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] (C C' : TiltChart TD ek)
    (hle : C.D.R ≤ commonLocalization C₁ C₂) (hC' : C'.D.Rb ≤ R) (f : KV) (z y : TD.Kh) (hz : z ∈ C.D.R) (hy : y ∈ C'.D.R)
    (h : TD.ι f = z * y) :
    ∃ s d : C.zc.A, IsUnit (awayProductToQuotient H (chartSubalgebraEmbedding C hle d)) ∧ f * chartElement C.zc d = chartElement C.zc s := by
  obtain ⟨m, a, ha⟩ := exists_pow_mul_eq_of_away (isLocalizedDoubleChart C').hg C'.hR ⟨y, hy⟩
  have hAC : TD.AA ≤ C.D.R := le_of_eq_away C.hR
  refine exists_mul_eq_of_embedding_mul_eq_of_isUnit H C hle f (z * a) _ (mul_mem hz (hAC a.2)) (hAC (pow_mem C'.g.2 m)) (isUnit_awayProductToQuotient_denominator_pow H hC' m) ?_
  rw [h, ← ha]; ring

theorem exists_firstChart_fraction_of_secondChart (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] : ∀ s₂, ∃ s₁ d₁,
    IsUnit (torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le (ofChartAlgebra p C₁.zc C₁.P.J C₁.P.numUnmatched d₁)) ∧ chartElement C₂.zc s₂ * chartElement C₁.zc d₁ = chartElement C₁.zc s₁ := by
  intro s₂
  obtain ⟨s, d, hu, e⟩ := exists_mul_eq_of_embedding_eq_mul H C₁ C₂ (affineRing_left_le_commonLocalization C₁ C₂) H.tiltAffineRing_right_le (chartElement C₂.zc s₂) 1 _ (one_mem _)
    (embedding_mem_affineRing C₂ s₂) (one_mul _).symm
  exact ⟨s, d, by rw [torsorAlgebraToResidueQuotient_ofChartAlgebra H C₁ H.tiltAffineRing_left_le (affineRing_left_le_commonLocalization C₁ C₂)]; exact hu, e⟩

theorem exists_secondChart_fraction_of_firstChart (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] : ∀ s₁, ∃ s₂ d₂,
    IsUnit (torsorAlgebraToResidueQuotient H C₂ H.tiltAffineRing_right_le (ofChartAlgebra p C₂.zc C₂.P.J C₂.P.numUnmatched d₂)) ∧ chartElement C₁.zc s₁ * chartElement C₂.zc d₂ = chartElement C₂.zc s₂ := by
  intro s₁
  obtain ⟨s, d, hu, e⟩ := exists_mul_eq_of_embedding_eq_mul H C₂ C₁ (affineRing_right_le_commonLocalization C₁ C₂) H.tiltAffineRing_left_le (chartElement C₁.zc s₁) 1 _ (one_mem _)
    (embedding_mem_affineRing C₁ s₁) (one_mul _).symm
  exact ⟨s, d, by rw [torsorAlgebraToResidueQuotient_ofChartAlgebra H C₂ H.tiltAffineRing_right_le (affineRing_right_le_commonLocalization C₁ C₂)]; exact hu, e⟩

theorem exists_isUnit_mul_eq_of_ne_zero (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] (C C' : TiltChart TD ek)
    (hle : C.D.R ≤ commonLocalization C₁ C₂) (hC' : C'.D.Rb ≤ R) (f : KV) (hf : f ≠ 0) (z y z' y' : TD.Kh) (hz : z ∈ C.D.R)
    (hy : y ∈ C'.D.R) (hz' : z' ∈ C.D.R) (hy' : y' ∈ C'.D.R) (h : TD.ι f = z * y) (h' : TD.ι f⁻¹ = z' * y') :
    ∃ s d : C.zc.A, IsUnit (awayProductToQuotient H (chartSubalgebraEmbedding C hle d)) ∧ IsUnit (awayProductToQuotient H (chartSubalgebraEmbedding C hle s)) ∧
      f * chartElement C.zc d = chartElement C.zc s := by
  obtain ⟨s, d, hu, e⟩ := exists_mul_eq_of_embedding_eq_mul H C C' hle hC' f z y hz hy h
  obtain ⟨s', d', hu', e'⟩ := exists_mul_eq_of_embedding_eq_mul H C C' hle hC' f⁻¹ z' y' hz' hy' h'
  have hA : s * s' = d * d' := Subtype.ext (by
    unfold chartElement at e e'
    push_cast
    rw [← e, ← e']
    field_simp)
  have hm : IsUnit (awayProductToQuotient H (chartSubalgebraEmbedding C hle s) * awayProductToQuotient H (chartSubalgebraEmbedding C hle s')) := by
    rw [← map_mul, ← map_mul, hA, map_mul, map_mul]; exact hu.mul hu'
  exact ⟨s, d, hu, isUnit_of_mul_isUnit_left hm, e⟩

theorem coordFactor_ne_zero_and_inv_mem (C : TiltChart TD ek) (k : Fin TD.r) : torsorCoord C k ≠ 0 ∧ (torsorCoord C k)⁻¹ ∈ C.D.R := by
  have aux : ∀ x : C.D.R, IsUnit x → (x : TD.Kh) ≠ 0 ∧ (x : TD.Kh)⁻¹ ∈ C.D.R := fun x hx => by
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hx
    have hK := congrArg (fun t : C.D.R => (t : TD.Kh)) hw
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at hK
    refine ⟨left_ne_zero_of_mul_eq_one hK, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right hK]; exact w.2
  unfold torsorCoord
  split_ifs with hk
  · exact aux _ (C.P.hlam k hk).1
  · obtain ⟨x, hx, hxu⟩ := C.P.unitX k hk
    rw [← hx]; exact aux x hxu

theorem embedding_componentEquation (C : TiltChart TD ek) (k : Fin TD.r) : TD.ι (componentEquation C.zc C.P.J C.P.componentLabel k) = TD.coord k / torsorCoord C k := by
  rw [← embedding_mul_coordFactor C k, mul_div_cancel_right₀ _ (coordFactor_ne_zero_and_inv_mem C k).1]

theorem exists_componentEquation_eq_mul_unit (H : TwoChartsAtPoint C₁ C₂ R T) [IsLocalRing (R ⧸ Ideal.span {T})] : ∀ k, ∃ s₁ d₁,
    IsUnit (torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le (ofChartAlgebra p C₁.zc C₁.P.J C₁.P.numUnmatched d₁)) ∧
    IsUnit (torsorAlgebraToResidueQuotient H C₁ H.tiltAffineRing_left_le (ofChartAlgebra p C₁.zc C₁.P.J C₁.P.numUnmatched s₁)) ∧
    chartElement C₁.zc s₁ * componentEquation C₂.zc C₂.P.J C₂.P.componentLabel k = componentEquation C₁.zc C₁.P.J C₁.P.componentLabel k * chartElement C₁.zc d₁ := by
  intro k
  set x₁ := componentEquation C₁.zc C₁.P.J C₁.P.componentLabel k
  set x₂ := componentEquation C₂.zc C₂.P.J C₂.P.componentLabel k
  have hX := coord_ne_zero TD k
  have hL1 := coordFactor_ne_zero_and_inv_mem C₁ k
  have hL2 := coordFactor_ne_zero_and_inv_mem C₂ k
  have h1 : TD.ι x₁ = TD.coord k / torsorCoord C₁ k := embedding_componentEquation C₁ k
  have h2 : TD.ι x₂ = TD.coord k / torsorCoord C₂ k := embedding_componentEquation C₂ k
  have hx1 : x₁ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1; exact div_ne_zero hX hL1.1 h1.symm
  have hx2 : x₂ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h2; exact div_ne_zero hX hL2.1 h2.symm
  have hL1m : torsorCoord C₁ k ∈ C₁.D.R := by
    unfold torsorCoord; split_ifs
    · exact (C₁.P.lam k).2
    · exact le_of_eq_away C₁.hR (coord_mem_and_tiltCoord_mem TD k).1
  have hL2m : torsorCoord C₂ k ∈ C₂.D.R := by
    unfold torsorCoord; split_ifs
    · exact (C₂.P.lam k).2
    · exact le_of_eq_away C₂.hR (coord_mem_and_tiltCoord_mem TD k).1
  obtain ⟨s, d, hud, hus, e⟩ := exists_isUnit_mul_eq_of_ne_zero H C₁ C₂ (affineRing_left_le_commonLocalization C₁ C₂) H.tiltAffineRing_right_le (x₂ / x₁) (div_ne_zero hx2 hx1)
    (torsorCoord C₁ k) (torsorCoord C₂ k)⁻¹ (torsorCoord C₁ k)⁻¹ (torsorCoord C₂ k) hL1m hL2.2 hL1.2 hL2m
    (by rw [map_div₀, h1, h2]; field_simp [hL1.1, hL2.1, hX])
    (by rw [map_inv₀, map_div₀, h1, h2]; field_simp [hL1.1, hL2.1, hX])
  refine ⟨d, s, by rw [torsorAlgebraToResidueQuotient_ofChartAlgebra H C₁ H.tiltAffineRing_left_le (affineRing_left_le_commonLocalization C₁ C₂)]; exact hus,
    by rw [torsorAlgebraToResidueQuotient_ofChartAlgebra H C₁ H.tiltAffineRing_left_le (affineRing_left_le_commonLocalization C₁ C₂)]; exact hud, ?_⟩
  rw [← e]; field_simp

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.CommonLocalization
