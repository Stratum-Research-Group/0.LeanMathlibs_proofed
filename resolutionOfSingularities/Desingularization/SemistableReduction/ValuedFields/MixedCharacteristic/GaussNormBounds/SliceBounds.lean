import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.HenselianInvariance
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ChartRefinement.ValuationCenter
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RationalRankResidueDegree
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eval_le {P : Polynomial Ω} {ρ : ℝ≥0} (h : ∀ n, w (P.coeff n) ≤ ρ) {z : Ω} (hz : w z ≤ 1) :
    w (P.eval z) ≤ ρ := by
  rw [eval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz)).trans (h i)

theorem coeff_derivative_le {P : Polynomial Ω} {ρ : ℝ≥0} (h : ∀ n, w (P.coeff n) ≤ ρ) (n : ℕ) :
    w ((derivative P).coeff n) ≤ ρ := by
  rw [coeff_derivative, map_mul]
  have h1 : w ((n : Ω) + 1) ≤ 1 := by exact_mod_cast AdditiveCurves.SeparableValuationBounds.valuation_natCast_le_one (w := w) (n + 1)
  exact (mul_le_of_le_one_right zero_le h1).trans (h _)

theorem slice_le {S : Set Ω} {T : Ω} (hS : ∀ a ∈ S, w a ≤ 1) (hT : w T ≤ 1) :
    ∀ g ∈ Algebra.adjoin (valuationRing k w) (insert T S), w g ≤ 1 ∧
      ∃ g0 ∈ Algebra.adjoin (valuationRing k w) S, w g0 ≤ 1 ∧ w (g - g0) ≤ w T := by
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact ⟨hT, 0, zero_mem _, by simp, by simp⟩
    · exact ⟨hS a ha, a, Algebra.subset_adjoin ha, hS a ha, by simp⟩
  | algebraMap c =>
    exact ⟨ToricRefinement.valuation_le_one_of_isIntegral c, _, Subalgebra.algebraMap_mem _ c, ToricRefinement.valuation_le_one_of_isIntegral c, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨ha, a0, ha0, ha1, haT⟩ := iha
    obtain ⟨hb, b0, hb0, hb1, hbT⟩ := ihb
    refine ⟨(w.map_add _ _).trans (max_le ha hb), a0 + b0, add_mem ha0 hb0,
      (w.map_add _ _).trans (max_le ha1 hb1), ?_⟩
    rw [show a + b - (a0 + b0) = (a - a0) + (b - b0) by ring]
    exact (w.map_add _ _).trans (max_le haT hbT)
  | mul a b _ _ iha ihb =>
    obtain ⟨ha, a0, ha0, ha1, haT⟩ := iha
    obtain ⟨hb, b0, hb0, hb1, hbT⟩ := ihb
    refine ⟨by rw [map_mul]; exact mul_le_one' ha hb, a0 * b0, mul_mem ha0 hb0,
      by rw [map_mul]; exact mul_le_one' ha1 hb1, ?_⟩
    rw [show a * b - a0 * b0 = (a - a0) * b + a0 * (b - b0) by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le hb).trans haT
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le ha1).trans hbT

theorem isIntegral_of_isRoot {F : IntermediateField k Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ F) (h0 : P ≠ 0)
    {a : Ω} (ha : P.eval a = 0) : IsIntegral F a := by
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts P).1
    ((Polynomial.lifts_iff_coeff_lifts P).2 fun n => ⟨⟨_, hP n⟩, rfl⟩ : P ∈ Polynomial.lifts (algebraMap F Ω))
  have hQ0 : Q ≠ 0 := fun h => h0 (by rw [← hQ, h, Polynomial.map_zero])
  have hal : IsAlgebraic F a := ⟨Q, hQ0, by rw [aeval_def, ← eval_map, hQ]; exact ha⟩
  exact hal.isIntegral

theorem isIntegral_sup_of_simple {F : IntermediateField k Ω} {g : Ω} (hg : IsIntegral F g) :
    ∀ a ∈ F ⊔ k⟮g⟯, IsIntegral F a := fun a ha => by
  obtain ⟨P, -, rfl⟩ := AdditiveCurves.SeparableValuationBounds.mem_sup_adjoin_simple hg ha
  exact AdditiveCurves.SeparableValuationBounds.isIntegral_aeval hg P

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
