import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StepListRecords
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LaurentMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionEval
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebraMap
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TriviallyValuedCenter
open Desingularization.LogResolution.LocalMonomialization

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem mem_centerSubalgebra_adjoin_iff_of_isTriviallyValued (κ1 κS : Subfield Ω) (G : Finset Ω) (hκ : κ1 ≤ κS) (hTV : IsTriviallyValued w κS)
    (hκS : (κS : Set Ω) = (IntermediateField.adjoin κ1 (G : Set Ω) : Set Ω)) (s : Set Ω) (f : Ω) :
    f ∈ centerSubalgebra w (Algebra.adjoin κS s) ↔ f ∈ centerSubalgebra w (Algebra.adjoin κ1 ((G : Set Ω) ∪ s)) := by
  have hGS : ∀ g ∈ (G : Set Ω), g ∈ κS := fun g hg => by
    rw [← SetLike.mem_coe, hκS]; exact IntermediateField.subset_adjoin _ _ hg
  have hsub : ∀ f ∈ Algebra.adjoin κ1 ((G : Set Ω) ∪ s), f ∈ Algebra.adjoin κS s := by
    intro f hf
    have h' : f ∈ (Algebra.adjoin κ1 ((G : Set Ω) ∪ s)).toSubring := hf
    rw [Algebra.adjoin_eq_ring_closure] at h'
    show f ∈ (Algebra.adjoin κS s).toSubring
    rw [Algebra.adjoin_eq_ring_closure]
    refine Subring.closure_mono ?_ h'
    rintro x (⟨c, rfl⟩ | hx | hx)
    · exact Or.inl ⟨⟨c, hκ c.2⟩, rfl⟩
    · exact Or.inl ⟨⟨x, hGS x hx⟩, rfl⟩
    · exact Or.inr hx
  have h1 : Subring.closure (Set.range (algebraMap κ1 Ω) ∪ (G : Set Ω)) ≤
      (Algebra.adjoin κ1 ((G : Set Ω) ∪ s)).toSubring := by
    rw [Subring.closure_le]
    rintro x (⟨c, rfl⟩ | hx)
    · exact Subalgebra.algebraMap_mem _ c
    · exact Algebra.subset_adjoin (Or.inl hx)
  have h2 : Subring.closure (Set.range (algebraMap κ1 Ω) ∪ (G : Set Ω)) ≤ κS.toSubring := by
    rw [Subring.closure_le]
    rintro x (⟨c, rfl⟩ | hx)
    · exact hκ c.2
    · exact hGS x hx
  have hfrac : ∀ f ∈ Algebra.adjoin κS s, ∃ a ∈ Algebra.adjoin κ1 ((G : Set Ω) ∪ s),
      ∃ b ∈ Algebra.adjoin κ1 ((G : Set Ω) ∪ s), b ∈ κS ∧ b ≠ 0 ∧ f = a / b := by
    intro f hf
    have h' : f ∈ (Algebra.adjoin κS s).toSubring := hf
    rw [Algebra.adjoin_eq_ring_closure] at h'
    clear hf
    induction h' using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, rfl⟩ | hx
      · have hc : (c : Ω) ∈ (IntermediateField.adjoin κ1 (G : Set Ω)).toSubfield := by
          show (c : Ω) ∈ ((IntermediateField.adjoin κ1 (G : Set Ω) : IntermediateField κ1 Ω) : Set Ω)
          rw [← hκS]; exact c.2
        rw [IntermediateField.adjoin_toSubfield, Subfield.mem_closure_iff] at hc
        obtain ⟨a, ha, b, hb, hab⟩ := hc
        by_cases hb0 : b = 0
        · refine ⟨0, zero_mem _, 1, one_mem _, κS.one_mem, one_ne_zero, ?_⟩
          show (c : Ω) = 0 / 1
          rw [← hab, hb0]; simp
        · exact ⟨a, h1 ha, b, h1 hb, h2 hb, hb0, hab.symm⟩
      · exact ⟨x, Algebra.subset_adjoin (Or.inr hx), 1, one_mem _, κS.one_mem, one_ne_zero, by simp⟩
    | zero => exact ⟨0, zero_mem _, 1, one_mem _, κS.one_mem, one_ne_zero, by simp⟩
    | one => exact ⟨1, one_mem _, 1, one_mem _, κS.one_mem, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, hbS, hb0, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', hbS', hb0', rfl⟩ := hy
      exact ⟨a * b' + b * a', add_mem (mul_mem ha hb') (mul_mem hb ha'), b * b', mul_mem hb hb',
        mul_mem hbS hbS', mul_ne_zero hb0 hb0', by rw [div_add_div _ _ hb0 hb0']⟩
    | neg x _ hx =>
      obtain ⟨a, ha, b, hb, hbS, hb0, rfl⟩ := hx
      exact ⟨-a, neg_mem ha, b, hb, hbS, hb0, by rw [neg_div]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, hbS, hb0, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', hbS', hb0', rfl⟩ := hy
      exact ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb', mul_mem hbS hbS', mul_ne_zero hb0 hb0',
        by rw [div_mul_div_comm]⟩
  constructor
  · rintro ⟨g, hg, h, hh, hw, rfl⟩
    obtain ⟨a, ha, b, hb, hbS, hb0, rfl⟩ := hfrac g hg
    obtain ⟨a', ha', b', hb', hbS', hb0', rfl⟩ := hfrac h hh
    have hw1 : w b = 1 := hTV ⟨b, hbS⟩ hb0
    have hw1' : w b' = 1 := hTV ⟨b', hbS'⟩ hb0'
    rw [map_div₀, hw1', div_one] at hw
    have ha'0 : a' ≠ 0 := by rintro rfl; simp at hw
    refine ⟨a * b', mul_mem ha hb', a' * b, mul_mem ha' hb, ?_, ?_⟩
    · rw [map_mul, hw1, hw, mul_one]
    · field_simp
  · rintro ⟨g, hg, h, hh, hw, rfl⟩
    exact ⟨g, hsub g hg, h, hsub h hh, hw, rfl⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TriviallyValuedCenter
