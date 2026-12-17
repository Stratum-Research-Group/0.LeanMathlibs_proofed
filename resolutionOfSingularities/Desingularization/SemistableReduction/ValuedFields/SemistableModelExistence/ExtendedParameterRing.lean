import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ThetaSeries
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace BinomialSeriesExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : Polynomial Ω}
  {Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X]} {i : S.Index} {w₀ θ₀ U' : Ω}

noncomputable def parameterRing (S : MonomialChart w l) (i : S.Index) (θ w₀ θ₀ U' : Ω) : Subalgebra (valuationRing k w) Ω :=
  center w (Algebra.adjoin (valuationRing k w) (insert θ (insert θ₀ (insert U' (Set.range (update S i w₀))))))

theorem theta_mem_extendedRing : θ ∈ parameterRing S i θ w₀ θ₀ U' :=
  mem_center_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem unit_mem_extendedRing : U' ∈ parameterRing S i θ w₀ θ₀ U' := mem_center_of_mem (Algebra.subset_adjoin
  (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))

theorem t_zero_mem_extendedRing (o : Option S.Index) : update S i w₀ o ∈ parameterRing S i θ w₀ θ₀ U' :=
  mem_center_of_mem (Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨o, rfl⟩))))

theorem w_zero_mem_extendedRing : w₀ ∈ parameterRing S i θ w₀ θ₀ U' := by
  have := t_zero_mem_extendedRing (S := S) (i := i) (θ := θ) (w₀ := w₀) (θ₀ := θ₀) (U' := U') (some i)
  rwa [update_self] at this

theorem nu_mem_extendedRing : valuationAt S i w₀ ∈ parameterRing S i θ w₀ θ₀ U' := by
  rcases valuation_cases S i w₀ with hn | hn <;> rw [hn]
  · exact w_zero_mem_extendedRing
  · exact one_mem _

theorem baseSubring_le_extendedRing : substitution S i w₀ θ₀ ≤ parameterRing S i θ w₀ θ₀ U' := by
  apply center_mono; apply Algebra.adjoin_mono
  rintro y (rfl | hy)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))

theorem center_le_center_extendedRing {B B' : Subalgebra (valuationRing k w) Ω} (hBB : B ≤ center w B') : center w B ≤ center w B' := by
  intro f hf
  obtain ⟨g, hg, d, hd, hd1, rfl⟩ := hf
  obtain ⟨a, ha, b, hb, hb1, rfl⟩ := hBB hg
  obtain ⟨c, hc, e, he, he1, rfl⟩ := hBB hd
  have he0 : e ≠ 0 := by rintro rfl; simp at he1
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb1
  have hc1 : w c = 1 := by rw [map_div₀, he1, div_one] at hd1; exact hd1
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc1
  refine ⟨a * e, MulMemClass.mul_mem ha he, b * c, MulMemClass.mul_mem hb hc, by simp [hb1, hc1], ?_⟩
  field_simp

namespace ExpansionHypotheses
variable (h : ExpansionHypotheses S θ G Gt i w₀ θ₀ U')
include h

theorem x_zero_mem_extendedRing : S.x0 ∈ parameterRing S i θ w₀ θ₀ U' := by
  rcases i with ii | ii
  · have h1 : w (1 + U') = 1 := w.map_one_add_of_lt h.U1
    have h0 : (1 + U') ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hU1 : (1 + U') ∈ parameterRing S (Sum.inl ii) θ w₀ θ₀ U' := AddMemClass.add_mem (one_mem _) unit_mem_extendedRing
    have hx : S.x0 = update S (Sum.inl ii) w₀ none * (1 + U')⁻¹ := by
      rw [update_none, h.basePointAt_eq ii rfl, mul_assoc, mul_inv_cancel₀ h0, mul_one]
    rw [hx]
    exact MulMemClass.mul_mem (t_zero_mem_extendedRing none) (center_inv_mem hU1 h1)
  · have : update S (Sum.inr ii) w₀ none = S.x0 := by rw [update_none]; rfl
    rw [← this]; exact t_zero_mem_extendedRing none

theorem ring_le_extendedRing : S.R ≤ parameterRing S i θ w₀ θ₀ U' := by
  rw [h.std.2.2.2.2.2]
  apply center_le_center_extendedRing
  apply sup_le
  · apply Algebra.adjoin_le
    rintro y (rfl | ⟨j, rfl⟩)
    · exact h.x_zero_mem_extendedRing
    · by_cases hj : j = i
      · subst hj
        rw [h.ti]
        exact AddMemClass.add_mem w_zero_mem_extendedRing (MulMemClass.mul_mem nu_mem_extendedRing unit_mem_extendedRing)
      · rw [← update_ne S w₀ hj]; exact t_zero_mem_extendedRing (some j)
  · apply Algebra.adjoin_le
    rintro y rfl
    exact theta_mem_extendedRing

omit h in
theorem extendedRing_le_of_mem (hB : ∀ x ∈ insert θ (insert θ₀ (insert U' (Set.range (update S i w₀)))), w x ≤ 1) :
    ∀ x ∈ parameterRing S i θ w₀ θ₀ U', w x ≤ 1 := fun _ hx => center_le_one (adjoin_le_one hB) hx

theorem extendedRing_le : ∀ x ∈ parameterRing S i θ w₀ θ₀ U', w x ≤ 1 := by
  apply extendedRing_le_of_mem
  rintro y (rfl | rfl | rfl | ⟨o, rfl⟩)
  · exact h.theta_le
  · exact h.initialTheta_le
  · exact h.U1.le
  · exact h.initialParam_le o

end ExpansionHypotheses

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion
