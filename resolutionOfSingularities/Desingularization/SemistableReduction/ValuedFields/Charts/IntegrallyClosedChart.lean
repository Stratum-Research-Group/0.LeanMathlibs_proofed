import Desingularization.SemistableReduction.ValuedFields.Charts.ClearingDenominators
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuationCharts.StandardForm

set_option maxHeartbeats 1600000 in
theorem isIntegrallyClosed_chart {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [IsAlgClosed Ω] (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hS : IsStandardChart k Ω w) :
    IsNormalChart k Ω w := by
  have hI : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation.IsChartIndependent k Ω w := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation.algebraicIndependent_of (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart.chart_isPrestandard k Ω w)
  intro K C f hfK hint
  obtain ⟨-, θ, G, hGm, hGc, hker, hG0, hG1, hR⟩ := hS K C
  have : IsIntegrallyClosed C.base := by
    have := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.EtaleSemistableChart.isIntegrallyClosed (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.MonomialChartGaussValuation.isIntegrallyClosed_chart hI K C)
    rwa [coeff_zero_eq] at this
  have hB0 : (Algebra.adjoin C.base {θ}).restrictScalars (valuationRing k w) = C.base ⊔ Algebra.adjoin (valuationRing k w) {θ} := by
    unfold MonomialChart.base
    rw [← Algebra.adjoin_union_eq_adjoin_adjoin, Algebra.adjoin_union]
  have hBP : ∀ a, a ∈ C.base ⊔ Algebra.adjoin (valuationRing k w) {θ} ↔ a ∈ Algebra.adjoin C.base {θ} := fun a => by
    rw [← hB0]; rfl
  rw [hR] at hint ⊢
  obtain ⟨s, hs, hs1, q, hqm, hqc, hq0⟩ := exists_mul_clear_denominator hint
  have hl : G ∈ Polynomial.lifts (algebraMap C.base Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hGc n⟩, rfl⟩
  obtain ⟨Gp, hGp, -, hGpm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hGm
  have hinjm : Function.Injective (Polynomial.map (algebraMap C.base Ω)) :=
    Polynomial.map_injective _ Subtype.val_injective
  have hGp0 : Gp ≠ 0 := hGpm.ne_zero
  have key : ∀ u v : C.base[X], Gp = u * v → (u.map (algebraMap C.base Ω)).eval θ = 0 → IsUnit v := by
    intro u v huv hu0
    obtain ⟨Q, hQc, hQ⟩ := hker _ (fun i => by rw [coeff_map]; exact (u.coeff i).2) hu0
    have hlQ : Q ∈ Polynomial.lifts (algebraMap C.base Ω) := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hQc n⟩, rfl⟩
    obtain ⟨Qp, hQp⟩ := (Polynomial.mem_lifts Q).1 hlQ
    have hu' : u = Gp * Qp := hinjm (by rw [Polynomial.map_mul, hGp, hQp, hQ])
    have h2 : Gp * 1 = Gp * (Qp * v) := by rw [mul_one, ← mul_assoc, ← hu', ← huv]
    exact isUnit_iff_exists_inv.mpr ⟨Qp, by rw [mul_comm]; exact (mul_left_cancel₀ hGp0 h2).symm⟩
  have hGpirr : Irreducible Gp := by
    refine ⟨fun hu => ?_, @fun a b hab => ?_⟩
    · have h1 : Gp = 1 := hGpm.isUnit_iff.mp hu
      rw [← hGp, h1, Polynomial.map_one, eval_one] at hG0
      exact one_ne_zero hG0
    · have h0 := hG0
      rw [← hGp, hab, Polynomial.map_mul, eval_mul] at h0
      rcases mul_eq_zero.mp h0 with ha | hb
      · exact Or.inr (key a b hab ha)
      · exact Or.inl (key b a (by rw [hab, mul_comm]) hb)
  have hθint : IsIntegral C.base θ := ⟨Gp, hGpm, by rw [← eval_map, hGp]; exact hG0⟩
  have : Algebra.IsIntegral C.base (Algebra.adjoin C.base {θ}) :=
    Algebra.IsIntegral.adjoin (by rintro x rfl; exact hθint)
  have hsfB : IsIntegral (Algebra.adjoin C.base {θ}) (s * f) := by
    have hl2 : q ∈ Polynomial.lifts (algebraMap (Algebra.adjoin C.base {θ}) Ω) := by
      rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, (hBP _).mp (hqc n)⟩, rfl⟩
    obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl2 hqm
    exact ⟨Q, hQm, by rw [← eval_map, hQ]; exact hq0⟩
  have hsfP : IsIntegral C.base (s * f) := isIntegral_trans (A := Algebra.adjoin C.base {θ}) _ hsfB
  have hBK : C.base ⊔ Algebra.adjoin (valuationRing k w) {θ} ≤
      (IntermediateField.adjoin k (insert θ (C.base : Set Ω))).toSubalgebra.restrictScalars (valuationRing k w) :=
    sup_le (fun x hx => IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hx))
      (Algebra.adjoin_le (Set.singleton_subset_iff.2
        (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))))
  have hfK' : f ∈ IntermediateField.adjoin k (insert θ (C.base : Set Ω)) := by
    obtain ⟨g, hg, h, hh, -, rfl⟩ := C.exists_div hfK
    rw [hR] at hg hh
    exact div_mem (center_le_field hBK hg) (center_le_field hBK hh)
  have hsf : s * f ∈ IntermediateField.adjoin k (insert θ (C.base : Set Ω)) := mul_mem (hBK hs) hfK'
  have hG0' : (Gp.map (algebraMap C.base Ω)).eval θ = 0 := by rw [hGp]; exact hG0
  have hd1 : w ((derivative (Gp.map (algebraMap C.base Ω))).eval θ) = 1 := by rw [hGp]; exact hG1
  have hd0 : (derivative (Gp.map (algebraMap C.base Ω))).eval θ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hd1; exact zero_ne_one hd1
  have hdsf := mul_derivative_mem hGpm hGpirr hG0' hd0 hsf hsfP
  have hdB : (derivative (Gp.map (algebraMap C.base Ω))).eval θ ∈ Algebra.adjoin C.base {θ} := by
    rw [derivative_map, eval_map, ← aeval_def, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨_, rfl⟩
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, map_zero] at hs1; exact zero_ne_one hs1
  refine ⟨_ * (s * f), (hBP _).mpr hdsf, _ * s, mul_mem ((hBP _).mpr hdB) hs,
    by rw [map_mul, hd1, hs1, one_mul], ?_⟩
  field_simp

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
