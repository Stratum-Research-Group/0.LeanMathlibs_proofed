import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.MonomialCommonDenominator
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AssociatedCoordinates

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

theorem span_range_eq_of_associated {R : Type*} [CommRing R] {n : ℕ} (z z' : Fin n → R)
    (h : ∀ i, Associated (z i) (z' i)) : Ideal.span (Set.range z) = Ideal.span (Set.range z') := by
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ ⟨i, rfl⟩
  · obtain ⟨u, hu⟩ := h i
    have : z i = z' i * ((u⁻¹ : Rˣ) : R) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · obtain ⟨u, hu⟩ := h i
    rw [← hu]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem isRegularLocalModel_of_coords_eq_mul_units {κ : Subfield Ω} (K : IntermediateField κ Ω) (S : Subring Ω) (hw : ∀ y : S, w (y : Ω) ≤ 1)
    (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w S) {r c : ℕ} (x0 x0' : Fin r → K)
    (hx : ∀ i, x0 i ∈ MonomialFractionClosure.intersectCompletion w K S hw hκ) (hx' : ∀ i, x0' i ∈ MonomialFractionClosure.intersectCompletion w K S hw hκ)
    (y : Fin c → MonomialFractionClosure.intersectCompletion w K S hw hκ) (xs : Fin r → Ω) (hxs0 : ∀ i, xs i ≠ 0) (u e : Fin r → Ω)
    (hu : ∀ i, u i ∈ adicCompletion w S ∧ u i ≠ 0 ∧ (u i)⁻¹ ∈ adicCompletion w S ∧ (x0 i : Ω) = xs i * u i)
    (he : ∀ i, e i ∈ adicCompletion w S ∧ e i ≠ 0 ∧ (e i)⁻¹ ∈ adicCompletion w S ∧ (x0' i : Ω) = xs i * e i)
    (hreg : Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K S hw hκ) (Fin.append (fun i => ⟨x0' i, hx' i⟩) y)) :
    Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K S hw hκ) (Fin.append (fun i => ⟨x0 i, hx i⟩) y) := by
  obtain ⟨inst, h1, h2, h3, h4, hspan, hdim⟩ := hreg
  refine ⟨inst, h1, h2, h3, h4, ?_, hdim⟩
  rw [← hspan]
  apply span_range_eq_of_associated
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left]
    have hx00 : (x0 i : Ω) ≠ 0 := by
      rw [(hu i).2.2.2]
      exact mul_ne_zero (hxs0 i) (hu i).2.1
    have hx0K : x0 i ≠ 0 := fun h => hx00 (by rw [h]; rfl)
    have hx0'0 : (x0' i : Ω) ≠ 0 := by
      rw [(he i).2.2.2]
      exact mul_ne_zero (hxs0 i) (he i).2.1
    have hx0'K : x0' i ≠ 0 := fun h => hx0'0 (by rw [h]; rfl)
    have hv : ((x0' i / x0 i : K) : Ω) = e i * (u i)⁻¹ := by
      rw [IntermediateField.coe_div, (hu i).2.2.2, (he i).2.2.2]
      field_simp [hxs0 i, (hu i).2.1]
    have hvi : (((x0' i / x0 i)⁻¹ : K) : Ω) = u i * (e i)⁻¹ := by
      rw [IntermediateField.coe_inv, hv, mul_inv, inv_inv, mul_comm]
    have hvN : x0' i / x0 i ∈ MonomialFractionClosure.intersectCompletion w K S hw hκ := by
      show ((x0' i / x0 i : K) : Ω) ∈ adicCompletion w S
      rw [hv]
      exact mul_mem_adicCompletion w S hw (he i).1 (hu i).2.2.1
    have hviN : (x0' i / x0 i)⁻¹ ∈ MonomialFractionClosure.intersectCompletion w K S hw hκ := by
      show (((x0' i / x0 i)⁻¹ : K) : Ω) ∈ adicCompletion w S
      rw [hvi]
      exact mul_mem_adicCompletion w S hw (hu i).1 (he i).2.2.1
    have hv0 : x0' i / x0 i ≠ 0 := div_ne_zero hx0'K hx0K
    refine ⟨⟨⟨_, hvN⟩, ⟨_, hviN⟩, Subtype.ext (mul_inv_cancel₀ hv0), Subtype.ext (inv_mul_cancel₀ hv0)⟩, ?_⟩
    apply Subtype.ext
    show x0 i * (x0' i / x0 i) = x0' i
    rw [mul_div_cancel₀ _ hx0K]
  · simp only [Fin.append_right]
    exact Associated.refl _

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AssociatedCoordinates
