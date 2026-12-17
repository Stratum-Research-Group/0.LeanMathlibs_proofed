import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

namespace HenselianInvariance
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem essFiniteType_sup {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) (θ : Ω) :
    Algebra.EssFiniteType k (K ⊔ k⟮θ⟯ : IntermediateField k Ω) := by
  classical
  rw [IntermediateField.essFiniteType_iff] at hK ⊢
  obtain ⟨t, ht⟩ := hK
  refine ⟨insert θ t, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union, ht, sup_comm]

theorem eval_mem_of_coeff_mem {F : IntermediateField k Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ F) {a : Ω}
    (ha : a ∈ F) : P.eval a ∈ F := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem ha i)

theorem valuation_eval_eq_of_valuation_sub_lt {P G : Polynomial Ω} {θ t : Ω} (hPc : ∀ i, w (P.coeff i) ≤ 1)
    (hGc : ∀ i, w (G.coeff i) ≤ 1) (hθ : w θ ≤ 1) (hGθ : G.eval θ = 0)
    (h : w (t - θ) < w (P.eval θ)) :
    w t ≤ 1 ∧ w (P.eval t) = w (P.eval θ) ∧ w (G.eval t / P.eval t) < 1 := by
  have hP1 : w (P.eval θ) ≤ 1 := valuation_eval_le_one hPc hθ
  have ht : w t ≤ 1 := by
    have : t = (t - θ) + θ := by ring
    rw [this]
    exact (w.map_add _ _).trans (max_le (h.le.trans hP1) hθ)
  have hPt : w (P.eval t) = w (P.eval θ) :=
    Valuation.map_eq_of_sub_lt w ((valuation_eval_sub_le hPc ht hθ).trans_lt h)
  have hpos : 0 < w (P.eval θ) := lt_of_le_of_lt zero_le h
  have hGt : w (G.eval t) ≤ w (t - θ) := by
    have := valuation_eval_sub_le hGc ht hθ
    rwa [hGθ, sub_zero] at this
  refine ⟨ht, hPt, ?_⟩
  rw [map_div₀, hPt]
  exact (div_lt_one hpos).2 (hGt.trans_lt h)

theorem isMonomial_eval_of_isHenselRoot {K K' : IntermediateField k Ω} (C : ValuationChart w K) (C' : ValuationChart w K') {G P : Polynomial Ω}
    {θ₀ θ t : Ω} (hR : C'.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (groundValuationRing k w) {θ})) (hmono : ∀ f, C.IsMonomial f → C'.IsMonomial f)
    (hG : IsHenselRoot w C.R G θ₀ θ) (hP : ∀ i, P.coeff i ∈ C.R) (ht : t ∈ C.R)
    (htθ : w (t - θ) < w (P.eval θ)) (hPt : C.IsMonomial (P.eval t)) (hGt : G.eval t / P.eval t ∈ C.R) :
    C'.IsMonomial (P.eval θ) := by
  have hCR : C.R ≤ C'.R := by rw [hR]; exact le_sup_left.trans (le_centerSubalgebra _)
  have hθ : θ ∈ C'.R := by
    rw [hR]; exact le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (groundValuationRing k w) {θ} ≤ _) (Algebra.subset_adjoin rfl))
  have hP1 : w (P.eval θ) ≤ 1 := C'.valuation_le_one (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.eval_mem_of_coeff_mem (fun i => hCR (hP i)) hθ)
  have h1 : w (t - θ) < 1 := htθ.trans_le hP1
  obtain ⟨e, he, he1, hGe⟩ := hG.exists_eval_eq_sub_mul_unit hCR (fun f hf => C'.valuation_le_one hf) hθ (hCR ht) h1
  obtain ⟨q, hq, hPq⟩ := exists_eval_sub_eq_mul (R := C'.R) (fun i => hCR (hP i)) hθ (hCR ht)
  have e0 : e ≠ 0 := by rintro rfl; simp at he1
  have P0 := hPt.ne_zero
  have hPtθ : w (P.eval t) = w (P.eval θ) := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [← neg_sub, Valuation.map_neg, hPq, map_mul, Valuation.map_sub_swap]
    exact (mul_le_of_le_one_right' (C'.valuation_le_one hq)).trans_lt htθ
  refine (hmono _ hPt).of_valuation_sub_div_lt_one ?_ ?_
  · have : (P.eval θ - P.eval t) / P.eval t = -(G.eval t / P.eval t) * e⁻¹ * q := by
      rw [hPq, hGe]; field_simp; ring
    rw [this]
    exact mul_mem (mul_mem (neg_mem (hCR hGt)) (C'.inv_mem_of_valuation_eq_one he he1)) hq
  · have hpos : 0 < w (P.eval θ) := lt_of_le_of_lt zero_le htθ
    rw [map_div₀, hPq, map_mul, hPtθ]
    calc w (θ - t) * w q / w (P.eval θ) ≤ w (θ - t) / w (P.eval θ) := by
          gcongr; exact mul_le_of_le_one_right' (C'.valuation_le_one hq)
      _ < 1 := (div_lt_one hpos).2 (by rwa [Valuation.map_sub_swap])

end HenselianInvariance

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
