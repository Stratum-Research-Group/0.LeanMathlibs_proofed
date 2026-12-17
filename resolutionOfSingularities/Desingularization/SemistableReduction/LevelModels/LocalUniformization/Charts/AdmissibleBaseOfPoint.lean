import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CoordinatesWithTheta
noncomputable section

open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {F : Type u} [Field F] [Algebra k F]

theorem map_algebraMap_mul_of_eq {R : Subalgebra (groundValuationRing k w) Ω} (P : R →ₐ[groundValuationRing k w] F) (c : k) (hc : c ≠ 0) (z z' : R)
    (h : (z' : Ω) = algebraMap k Ω c * z) : P z' = algebraMap k F c * P z := by
  have hcΩ : algebraMap k Ω c ≠ 0 := by simpa using hc
  have hcF : algebraMap k F c ≠ 0 := by simpa using hc
  rcases le_total (w (algebraMap k Ω c)) 1 with h1 | h1
  · have e : z' = (⟨c, h1⟩ : groundValuationRing k w) • z :=
      Subtype.ext (by rw [h, Subalgebra.coe_smul, Algebra.smul_def]; rfl)
    rw [e, map_smul, Algebra.smul_def]; rfl
  · have h2 : w (algebraMap k Ω c⁻¹) ≤ 1 := by
      rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ h1
    have e : z = (⟨c⁻¹, h2⟩ : groundValuationRing k w) • z' := Subtype.ext (by
      rw [Subalgebra.coe_smul, Algebra.smul_def, h]
      show (z : Ω) = algebraMap k Ω c⁻¹ * _
      rw [map_inv₀, inv_mul_cancel_left₀ hcΩ])
    have hP : P z = algebraMap k F c⁻¹ * P z' := by
      conv_lhs => rw [e, map_smul, Algebra.smul_def]
      rfl
    rw [hP, map_inv₀, mul_inv_cancel_left₀ hcF]

theorem valuation_algebraMap_le_one_of_le_one (v : Valuation F ℝ≥0) {R : Subalgebra (groundValuationRing k w) Ω} (P : R →ₐ[groundValuationRing k w] F)
    (hPc : ∀ f : R, v (P f) ≤ 1 ∧ (w (f : Ω) < 1 → v (P f) < 1)) (c : k) (hc : w (algebraMap k Ω c) ≤ 1) :
    v (algebraMap k F c) ≤ 1 ∧ (w (algebraMap k Ω c) < 1 → v (algebraMap k F c) < 1) := by
  have h := hPc (algebraMap (groundValuationRing k w) R ⟨c, hc⟩)
  rw [P.commutes] at h
  exact h

theorem valuation_algebraMap_le_of_le (v : Valuation F ℝ≥0) {R : Subalgebra (groundValuationRing k w) Ω} (P : R →ₐ[groundValuationRing k w] F)
    (hPc : ∀ f : R, v (P f) ≤ 1 ∧ (w (f : Ω) < 1 → v (P f) < 1)) (c c' : k)
    (h : w (algebraMap k Ω c) ≤ w (algebraMap k Ω c')) : v (algebraMap k F c) ≤ v (algebraMap k F c') := by
  by_cases h0 : c' = 0
  · rw [h0, map_zero, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h
    have : c = 0 := by simpa using h
    rw [this, h0]
  · have hF : v (algebraMap k F c') ≠ 0 := by simpa using h0
    have h1 : w (algebraMap k Ω (c / c')) ≤ 1 := by
      rw [map_div₀, map_div₀]; exact div_le_one_of_le₀ h zero_le
    have h2 := (valuation_algebraMap_le_one_of_le_one v P hPc _ h1).1
    rwa [map_div₀, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hF)] at h2

theorem isAdmissibleBase_of_point (v : Valuation F ℝ≥0) (hw : HenselianValuations.IsAdmissibleBase k Ω w) {π : k} (hπ0 : π ≠ 0)
    (hπ : w (algebraMap k Ω π) < 1) {R : Subalgebra (groundValuationRing k w) Ω} (P : R →ₐ[groundValuationRing k w] F)
    (hPc : ∀ f : R, v (P f) ≤ 1 ∧ (w (f : Ω) < 1 → v (P f) < 1)) : HenselianValuations.IsAdmissibleBase k F v := by
  classical
  rcases hw with hw | hg
  · exact absurd hπ (by rw [hw π hπ0]; exact lt_irrefl _)
  refine Or.inr ⟨hg.1, ⟨π, ?_, ?_⟩, ?_⟩
  · show v (algebraMap k F π) ≠ 0
    simpa using hπ0
  · exact ((valuation_algebraMap_le_one_of_le_one v P hPc π hπ.le).2 hπ).ne
  · let φ : ℝ≥0 → ℝ≥0 := fun a =>
      if h : ∃ c : k, w (algebraMap k Ω c) = a then v (algebraMap k F h.choose) else 0
    refine (hg.2.2.image φ).mono ?_
    rintro _ ⟨c, rfl⟩
    refine ⟨w (algebraMap k Ω c), ⟨c, rfl⟩, ?_⟩
    have h : ∃ c' : k, w (algebraMap k Ω c') = w (algebraMap k Ω c) := ⟨c, rfl⟩
    show φ (w (algebraMap k Ω c)) = v (algebraMap k F c)
    simp only [φ, dif_pos h]
    exact le_antisymm (valuation_algebraMap_le_of_le v P hPc _ _ h.choose_spec.le) (valuation_algebraMap_le_of_le v P hPc _ _ h.choose_spec.ge)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems
