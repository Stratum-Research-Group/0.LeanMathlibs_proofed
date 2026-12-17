import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraUnramified
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReductionSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace OverlapAlgebra
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ReductionSurjectivity

variable {p : ℕ} [Fact p.Prime] {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] {π : IdealSheaf Λ KV}
  {U : PointSpace Λ KV}

lemma chartElement_mul (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (a b : c.A) : chartElement c (a * b) = chartElement c a * chartElement c b := by
  simp [chartElement]

lemma chartElement_one (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) : chartElement c 1 = 1 := by simp [chartElement]

lemma ofChartAlgebra_mul (c : ZariskiChart p π U) (J : Finset (Fin c.n)) (r' : ℕ) (a b : c.A) :
    ofChartAlgebra p c J r' (a * b) = ofChartAlgebra p c J r' a * ofChartAlgebra p c J r' b := by
  simp only [ofChartAlgebra, map_mul]

lemma ofChartAlgebra_one (c : ZariskiChart p π U) (J : Finset (Fin c.n)) (r' : ℕ) : ofChartAlgebra p c J r' 1 = 1 := by
  simp only [ofChartAlgebra, map_one]

lemma ofChartAlgebra_add (c : ZariskiChart p π U) (J : Finset (Fin c.n)) (r' : ℕ) (a b : c.A) :
    ofChartAlgebra p c J r' (a + b) = ofChartAlgebra p c J r' a + ofChartAlgebra p c J r' b := by
  simp only [ofChartAlgebra, map_add]

lemma reductionModPMonomial_coordinate (c : ZariskiChart p π U) (i : Fin c.n) : reductionModPMonomial c (c.xA i) = Ideal.Quotient.mk _ (c.C.coord i) := by
  rw [reductionModPMonomial, RingHom.comp_apply, c.hx i]; rfl

lemma ofChartRing_coord (c : ZariskiChart p π U) (J : Finset (Fin c.n)) (r' : ℕ) (i : Fin c.n) :
    ofChartRing p c.C J r' (c.C.coord i) = ofChartAlgebra p c J r' (c.xA i) := by
  simp only [ofChartAlgebra, ofChartRing, reductionModPMonomial_coordinate]

lemma ofChartAlgebra_monomial_mul_eq_zero (c : ZariskiChart p π U) (J : Finset (Fin c.n)) (r' : ℕ) (s : c.A) :
    ofChartAlgebra p c J r' ((∏ i, c.xA i ^ c.C.α i) * s) = 0 := by
  have : reductionModPMonomial c (∏ i, c.xA i ^ c.C.α i) = 0 := by
    simp only [map_prod, map_pow, reductionModPMonomial_coordinate]
    simp only [← map_pow, ← map_prod]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  simp only [ofChartAlgebra, map_mul, this, map_zero, zero_mul]

lemma mem_span_monomial_of_reductionModPMonomial_eq_zero (c : ZariskiChart p π U) {a : c.A} (h : reductionModPMonomial c a = 0) : a ∈ Ideal.span {∏ i, c.xA i ^ c.C.α i} := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (c.fch.ι a)
  rw [reductionModPMonomial, RingHom.comp_apply, ← hs] at h
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have := (c.fch.modπ 1).2 a ⟨x * c.C.g + y, by
    rw [← hs, Ideal.Quotient.eq, ← hxy]
    refine Ideal.mem_span_singleton'.2 ⟨x, ?_⟩
    simp only [StrictLogChart.definingEquation, StrictLogChart.monomial, pow_one]; ring⟩
  rwa [pow_one] at this

lemma ofChartAlgebra_eq_of_chartElement_eq (c : ZariskiChart p π U) (J : Finset (Fin c.n)) (r' : ℕ) {a b : c.A}
    (h : chartElement c a = chartElement c b) : ofChartAlgebra p c J r' a = ofChartAlgebra p c J r' b := by
  rw [show a = b from Subtype.ext h]

section

variable {p : ℕ} [Fact p.Prime] {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] {π : IdealSheaf Λ KV}
  {U : PointSpace Λ KV} {c₁ c₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {J₁ : Finset (Fin c₁.n)} {J₂ : Finset (Fin c₂.n)}
  {r r₁ r₂ : ℕ} {lab₁ : Fin r ≃ ↥J₁ ⊕ Fin r₁} {lab₂ : Fin r ≃ ↥J₂ ⊕ Fin r₂} {W : Type u} [CommRing W]
  {u₁ : TorsorAlgebra p c₁.C J₁ r₁ →+* W} {u₂ : TorsorAlgebra p c₂.C J₂ r₂ →+* W}

noncomputable abbrev unitImageSubmonoid (u₁ : TorsorAlgebra p c₁.C J₁ r₁ →+* W) : Submonoid (TorsorAlgebra p c₁.C J₁ r₁) := (IsUnit.submonoid W).comap u₁

abbrev LocalizationAtUnitImage (u₁ : TorsorAlgebra p c₁.C J₁ r₁ →+* W) : Type u := Localization (unitImageSubmonoid u₁)

lemma chartElement_add (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (a b : c.A) : chartElement c (a + b) = chartElement c a + chartElement c b := by
  simp [chartElement]

variable (hC : DefineSamePoint c₁ c₂ J₁ J₂ lab₁ lab₂ u₁ u₂)

noncomputable def reprNumerator (s₂ : c₂.A) : c₁.A := (hC.z12 s₂).choose

noncomputable def reprDenominator (s₂ : c₂.A) : c₁.A := (hC.z12 s₂).choose_spec.choose

lemma isUnit_reprDenominator (s₂ : c₂.A) : IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ (reprDenominator hC s₂))) :=
  (hC.z12 s₂).choose_spec.choose_spec.1

lemma chartElement_mul_reprDenominator (s₂ : c₂.A) : chartElement c₂ s₂ * chartElement c₁ (reprDenominator hC s₂) = chartElement c₁ (reprNumerator hC s₂) :=
  (hC.z12 s₂).choose_spec.choose_spec.2

noncomputable def reprDenominatorMem (s₂ : c₂.A) : unitImageSubmonoid u₁ := ⟨ofChartAlgebra p c₁ J₁ r₁ (reprDenominator hC s₂), isUnit_reprDenominator hC s₂⟩

noncomputable def chartElementFraction (s₂ : c₂.A) : LocalizationAtUnitImage u₁ := IsLocalization.mk' _ (ofChartAlgebra p c₁ J₁ r₁ (reprNumerator hC s₂)) (reprDenominatorMem hC s₂)

lemma chartElementFraction_eq_localizationMk (s₂ : c₂.A) (s d : c₁.A) (y : unitImageSubmonoid u₁) (hy : (y : TorsorAlgebra p c₁.C J₁ r₁) = ofChartAlgebra p c₁ J₁ r₁ d)
    (h : chartElement c₂ s₂ * chartElement c₁ d = chartElement c₁ s) : chartElementFraction hC s₂ = IsLocalization.mk' _ (ofChartAlgebra p c₁ J₁ r₁ s) y := by
  unfold chartElementFraction
  rw [IsLocalization.mk'_eq_iff_eq]
  congr 1
  rw [hy]
  simp only [reprDenominatorMem, ← ofChartAlgebra_mul]
  apply ofChartAlgebra_eq_of_chartElement_eq
  rw [chartElement_mul, chartElement_mul, ← chartElement_mul_reprDenominator hC s₂, ← h]
  ring

lemma localizationMk_ofChartAlgebra_eq_algebraMap (s d c : c₁.A) (y : unitImageSubmonoid u₁) (hy : (y : TorsorAlgebra p c₁.C J₁ r₁) = ofChartAlgebra p c₁ J₁ r₁ d)
    (h : chartElement c₁ s = chartElement c₁ c * chartElement c₁ d) :
    IsLocalization.mk' (LocalizationAtUnitImage u₁) (ofChartAlgebra p c₁ J₁ r₁ s) y = algebraMap _ _ (ofChartAlgebra p c₁ J₁ r₁ c) := by
  rw [IsLocalization.mk'_eq_iff_eq_mul, hy, ← map_mul, ← ofChartAlgebra_mul]
  congr 1
  exact ofChartAlgebra_eq_of_chartElement_eq c₁ J₁ r₁ (by rw [chartElement_mul, h])

include hC in
lemma chartElementFraction_eq_algebraMap_of_chartElement_eq (s₂ : c₂.A) (s : c₁.A) (h : chartElement c₂ s₂ = chartElement c₁ s) :
    chartElementFraction hC s₂ = algebraMap _ _ (ofChartAlgebra p c₁ J₁ r₁ s) := by
  rw [chartElementFraction_eq_localizationMk hC s₂ s 1 1 (ofChartAlgebra_one c₁ J₁ r₁).symm (by rw [chartElement_one, mul_one, h]), IsLocalization.mk'_one]

noncomputable def chartRingToLocalization : c₂.A →+* LocalizationAtUnitImage u₁ where
  toFun := chartElementFraction hC
  map_one' := by
    rw [chartElementFraction_eq_algebraMap_of_chartElement_eq hC 1 1 (by rw [chartElement_one, chartElement_one]), ofChartAlgebra_one, map_one]
  map_zero' := by
    rw [chartElementFraction_eq_algebraMap_of_chartElement_eq hC 0 0 (by simp [chartElement])]
    simp [ofChartAlgebra]
  map_mul' a b := by
    rw [chartElementFraction_eq_localizationMk hC (a * b) (reprNumerator hC a * reprNumerator hC b) (reprDenominator hC a * reprDenominator hC b) (reprDenominatorMem hC a * reprDenominatorMem hC b)
      (by rw [Submonoid.coe_mul, ofChartAlgebra_mul]; rfl)
      (by rw [chartElement_mul, chartElement_mul, chartElement_mul, ← chartElement_mul_reprDenominator hC a, ← chartElement_mul_reprDenominator hC b]; ring), ofChartAlgebra_mul, IsLocalization.mk'_mul]
    rfl
  map_add' a b := by
    rw [chartElementFraction_eq_localizationMk hC (a + b) (reprNumerator hC a * reprDenominator hC b + reprNumerator hC b * reprDenominator hC a) (reprDenominator hC a * reprDenominator hC b) (reprDenominatorMem hC a * reprDenominatorMem hC b)
      (by rw [Submonoid.coe_mul, ofChartAlgebra_mul]; rfl)
      (by rw [chartElement_add, chartElement_mul, chartElement_add, chartElement_mul, chartElement_mul, ← chartElement_mul_reprDenominator hC a, ← chartElement_mul_reprDenominator hC b]; ring),
      ofChartAlgebra_add, ofChartAlgebra_mul, ofChartAlgebra_mul]
    exact IsLocalization.mk'_add (S := LocalizationAtUnitImage u₁) _ _ _ _

lemma chartRingToLocalization_apply (s₂ : c₂.A) : chartRingToLocalization hC s₂ = chartElementFraction hC s₂ := rfl

noncomputable def quotientToLocalization : QuotientPMonomial p c₂.C →+* LocalizationAtUnitImage u₁ :=
  (reductionModPMonomial c₂).liftOfSurjective (reduction_surjective c₂) ⟨chartRingToLocalization hC, by
    intro a ha
    have hle : Ideal.span {∏ i, c₂.xA i ^ c₂.C.α i} ≤ RingHom.ker (chartRingToLocalization hC) := by
      rw [Ideal.span_le]
      rintro x rfl
      obtain ⟨s₁, d₁, hu, he⟩ := hC.zπ
      rw [SetLike.mem_coe, RingHom.mem_ker, chartRingToLocalization_apply,
        chartElementFraction_eq_localizationMk hC _ ((∏ i, c₁.xA i ^ c₁.C.α i) * s₁) d₁ ⟨_, hu⟩ rfl (by rw [he, chartElement_mul]), ofChartAlgebra_monomial_mul_eq_zero,
        IsLocalization.mk'_zero]
    exact hle (mem_span_monomial_of_reductionModPMonomial_eq_zero c₂ ha)⟩

lemma quotientToLocalization_reductionModPMonomial (s₂ : c₂.A) : quotientToLocalization hC (reductionModPMonomial c₂ s₂) = chartElementFraction hC s₂ := RingHom.liftOfSurjective_comp_apply _ _ _ _

end

end OverlapAlgebra

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
