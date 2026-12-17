import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NewtonIteration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration
namespace PrimitiveHenselRoot
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem centerSubalgebra_le {K : IntermediateField k Ω} (C : ValuationChart w K) {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (h : B ≤ C.R) :
    localizationAtCenterSubalgebra w B ≤ C.R := (centerSubalgebra_mono h).trans C.centerSubalgebra_ring.le

theorem centerSubalgebra_sup_adjoin_subset_localHenselization {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {G : Polynomial Ω} {θ₀ θ : Ω} (h : IsHenselRoot w B G θ₀ θ) :
    (localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ}) : Set Ω) ⊆ localHenselization w B := fun _ hf =>
  ⟨G, θ₀, θ, h.1, fun i => le_centerSubalgebra B (h.2.1 i), le_centerSubalgebra B h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, hf⟩

theorem mem_localHenselization_of_isHenselRoot {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {G : Polynomial Ω} {θ₀ θ : Ω} (h : IsHenselRoot w B G θ₀ θ) :
    θ ∈ localHenselization w B :=
  centerSubalgebra_sup_adjoin_subset_localHenselization h (le_centerSubalgebra _ (le_sup_right (a := B) (Algebra.subset_adjoin rfl)))

theorem localHenselization_mono {B B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (h : B ≤ B') : localHenselization w B ⊆ localHenselization w B' := by
  rintro f ⟨G, θ₀, θ, hm, hc, h0, h1, h2, h3, hf⟩
  exact ⟨G, θ₀, θ, hm, fun i => centerSubalgebra_mono h (hc i), centerSubalgebra_mono h h0, h1, h2, h3,
    centerSubalgebra_mono (sup_le_sup_right h _) hf⟩

theorem exists_isHenselRoot_of_mem_localHenselization {K : IntermediateField k Ω} (C : ValuationChart w K) {f : Ω} (hf : f ∈ localHenselization w C.R) :
    ∃ G θ₀ θ, IsHenselRoot w C.R G θ₀ θ ∧ f ∈ localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ}) := by
  obtain ⟨G, θ₀, θ, hm, hc, h0, h1, h2, h3, hf⟩ := hf
  have e : ∀ x, x ∈ localizationAtCenter w C.R → x ∈ C.R := fun x hx => by rw [← C.centerSubalgebra_ring]; exact hx
  exact ⟨G, θ₀, θ, ⟨hm, fun i => e _ (hc i), e _ h0, h1, h2, h3⟩, hf⟩

theorem mem_ring_of_mem_localHenselization (hN : ChartRingsNormal k Ω w) {K : IntermediateField k Ω} (C : ValuationChart w K) {f : Ω}
    (hfK : f ∈ K) (hf : f ∈ localHenselization w C.R) : f ∈ C.R := by
  obtain ⟨G, θ₀, θ, hH, hf⟩ := exists_isHenselRoot_of_mem_localHenselization C hf
  have hKR : C.R ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) := fun x hx => C.mem_field_of_mem_ring hx
  have hc : ∀ i, ((minpoly K θ).coeff i : Ω) ∈ C.R := fun i =>
    hN K C _ ((minpoly K θ).coeff i).2 (hH.minpoly_coeff_isIntegral hKR i)
  obtain ⟨hH', -⟩ := hH.isHenselRoot_minpoly_and_exists_unit hKR le_rfl (fun x hx => C.valuation_le_one hx) hc
  have := hH'.mem_of_mem_adjoin hKR (fun x hx => C.valuation_le_one hx) (by rw [natDegree_map]) hfK hf
  rwa [C.centerSubalgebra_ring] at this

theorem valuation_sub_eq_one_of_roots {G : Polynomial Ω} (hm : G.Monic) (hc : ∀ i, w (G.coeff i) ≤ 1) {θ β : Ω}
    (hθ : G.eval θ = 0) (hd : w ((derivative G).eval θ) = 1) (hβ : G.eval β = 0) (hne : β ≠ θ) :
    w (β - θ) = 1 := by
  have hθ1 := valuation_le_one_of_monic_of_eval_eq_zero hm hc hθ
  have hβ1 := valuation_le_one_of_monic_of_eval_eq_zero hm hc hβ
  set H := G /ₘ (X - C θ) with hH
  have hGH : G = (X - C θ) * H := by
    have := modByMonic_add_div G (X - C θ)
    rw [modByMonic_X_sub_C_eq_C_eval, hθ, C_0, zero_add] at this; exact this.symm
  have hXc : ∀ i, (X - C θ).coeff i ∈ w.integer := fun i => by
    rw [coeff_sub, coeff_X, coeff_C]
    apply sub_mem
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact hθ1
      · exact zero_mem _
  have hHc : ∀ i, w (H.coeff i) ≤ 1 := (coeff_modByMonic_mem_and_coeff_divByMonic_mem (S := w.integer) hc hXc (monic_X_sub_C θ)).2
  have hHβ : H.eval β = 0 := by
    have := congrArg (eval β) hGH
    rw [eval_mul, hβ] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · simp only [eval_sub, eval_X, eval_C] at h; exact absurd (sub_eq_zero.1 h) hne
    · exact h
  have hd' : (derivative G).eval θ = H.eval θ := by
    rw [hGH, derivative_mul]; simp
  have h2 := valuation_eval_sub_le hHc hθ1 hβ1
  rw [hHβ, sub_zero, ← hd', hd, Valuation.map_sub_swap] at h2
  refine le_antisymm ?_ h2
  exact le_trans (Valuation.map_sub w β θ) (max_le hβ1 hθ1)

theorem exists_polynomial_separating_isHenselRoot {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (hA : ∀ f ∈ A, w f ≤ 1) (hAc : localizationAtCenterSubalgebra w A = A) {G : Polynomial Ω}
    {θ₀ θ : Ω} (h : IsHenselRoot w A G θ₀ θ) :
    ∃ P : Polynomial Ω, (∀ i, P.coeff i ∈ A) ∧ w (P.eval θ - 1) < 1 ∧
      ∀ β, G.eval β = 0 → β ≠ θ → w (P.eval β) < 1 := by
  set Q := G /ₘ (X - C θ₀) with hQ
  have hGQ : G = (X - C θ₀) * Q + C (G.eval θ₀) := by
    have := modByMonic_add_div G (X - C θ₀)
    rw [modByMonic_X_sub_C_eq_C_eval] at this
    rw [hQ]; nth_rw 1 [← this]; ring
  have hXc : ∀ i, (X - C θ₀).coeff i ∈ A.toSubring := fun i => by
    rw [coeff_sub, coeff_X, coeff_C]
    apply sub_mem
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact h.2.2.1
      · exact zero_mem _
  have hQc : ∀ i, Q.coeff i ∈ A := (coeff_modByMonic_mem_and_coeff_divByMonic_mem (S := A.toSubring) h.2.1 hXc (monic_X_sub_C θ₀)).2
  have hθ₀θ : w (θ₀ - θ) < 1 := by rw [Valuation.map_sub_swap]; exact h.2.2.2.2.2
  have hQ0 : (derivative G).eval θ₀ = Q.eval θ₀ := by
    rw [hGQ]; simp [derivative_mul]
  have hc1 : w (Q.eval θ₀) = 1 := by rw [← hQ0]; exact (h.valuation_derivative_eval_eq_one hA hθ₀θ).2
  have hcA : Q.eval θ₀ ∈ A := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.eval_mem_of_coeff_mem hQc h.2.2.1
  have hc0 : Q.eval θ₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hc1; exact zero_ne_one hc1
  have hciA : (Q.eval θ₀)⁻¹ ∈ A := by rw [← hAc]; exact inv_mem_centerSubalgebra (le_centerSubalgebra A hcA) hc1
  have hθ1 : w θ ≤ 1 := h.valuation_le_one hA
  have hθ₀1 : w θ₀ ≤ 1 := hA _ h.2.2.1
  have hQle : ∀ i, w (Q.coeff i) ≤ 1 := fun i => hA _ (hQc i)
  have hGle : ∀ i, w (G.coeff i) ≤ 1 := fun i => hA _ (h.2.1 i)
  refine ⟨Q * C (Q.eval θ₀)⁻¹, fun i => by rw [coeff_mul_C]; exact mul_mem (hQc i) hciA, ?_, ?_⟩
  · have e : (Q * C (Q.eval θ₀)⁻¹).eval θ - 1 = (Q.eval θ - Q.eval θ₀) * (Q.eval θ₀)⁻¹ := by
      rw [eval_mul, eval_C]; field_simp
    rw [e, map_mul, map_inv₀, hc1, inv_one, mul_one]
    exact lt_of_le_of_lt (valuation_eval_sub_le hQle hθ1 hθ₀1) h.2.2.2.2.2
  · intro β hβ hne
    have hd := valuation_sub_eq_one_of_roots h.1 hGle h.2.2.2.1 h.2.2.2.2.1 hβ hne
    have hβ₀ : w (β - θ₀) = 1 := by
      have : β - θ₀ = (β - θ) + (θ - θ₀) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [hd]; exact h.2.2.2.2.2), hd]
    have hG₀ : w (G.eval θ₀) < 1 := by
      have := valuation_eval_sub_le hGle hθ₀1 hθ1
      rw [h.2.2.2.1, sub_zero] at this
      exact lt_of_le_of_lt this hθ₀θ
    have e : (β - θ₀) * Q.eval β = - G.eval θ₀ := by
      have := congrArg (eval β) hGQ
      rw [eval_add, eval_mul, eval_C, hβ] at this
      simp only [eval_sub, eval_X, eval_C] at this
      linear_combination this.symm
    have hQβ : w (Q.eval β) < 1 := by
      have := congrArg w e
      rw [map_mul, hβ₀, one_mul, Valuation.map_neg] at this
      rw [this]; exact hG₀
    rw [eval_mul, eval_C, map_mul, map_inv₀, hc1, inv_one, mul_one]
    exact hQβ

theorem algHom_apply_eq_eval {K : IntermediateField k Ω} {M : IntermediateField K Ω} (ρ : M →ₐ[K] Ω) {P : Polynomial Ω}
    (hP : ∀ i, P.coeff i ∈ K) (x y : M) (hy : (y : Ω) = P.eval (x : Ω)) : ρ y = P.eval (ρ x) := by
  have hl : P ∈ Polynomial.lifts (algebraMap K Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hP n⟩, rfl⟩
  obtain ⟨PK, hPK⟩ := (Polynomial.mem_lifts P).1 hl
  have hy' : y = aeval x PK := by
    apply Subtype.ext
    have e := Polynomial.aeval_algHom_apply (IntermediateField.val M) x PK
    rw [hy, ← hPK, eval_map, ← aeval_def]
    simp
  rw [hy', ← Polynomial.aeval_algHom_apply, aeval_def, ← eval_map, hPK]

end PrimitiveHenselRoot
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
