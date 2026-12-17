import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IntegralityOfEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace PrimitiveHenselRoot
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [IsAlgClosed Ω]

theorem mem_localHenselization_of_isHenselRoot_adjoin (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) (hN : ChartRingsNormal k Ω w) (hU : ChartExtendsAlongHenselRoot k Ω w)
    {K : IntermediateField k Ω} (C : ValuationChart w K) {G₁ : Polynomial Ω} {θ₀₁ θ₁ : Ω}
    (h₁ : IsHenselRoot w C.R G₁ θ₀₁ θ₁) {G : Polynomial Ω} {θ₀ θ : Ω}
    (h : IsHenselRoot w (localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ₁})) G θ₀ θ) : θ ∈ localHenselization w C.R := by
  classical
  set B₁ := C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {θ₁} with hB₁
  set R₁ := localizationAtCenterSubalgebra w B₁ with hR₁
  have hKR : C.R ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) := fun x hx => C.mem_field_of_mem_ring hx
  have hRle : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have hθ₁1 : w θ₁ ≤ 1 := h₁.valuation_le_one hRle
  have hB₁le : ∀ f ∈ B₁, w f ≤ 1 :=
    valuation_le_one_of_mem_sup_adjoin hRle fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hθ₁1
  have hR₁le : ∀ f ∈ R₁, w f ≤ 1 := valuation_le_one_of_mem_centerSubalgebra hB₁le
  set E₁ : IntermediateField K Ω := K⟮θ₁⟯ with hE₁
  set M : IntermediateField K Ω := adjoin K {θ₁, θ} with hM
  have hθ₁M : θ₁ ∈ M := subset_adjoin K _ (Set.mem_insert _ _)
  have hθM : θ ∈ M := subset_adjoin K _ (Set.mem_insert_of_mem _ rfl)
  have hKM : ∀ x ∈ K, x ∈ M := fun x hx => M.algebraMap_mem ⟨x, hx⟩
  have hB₁M : B₁ ≤ (M.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) :=
    sup_le (fun x hx => hKM x (C.mem_field_of_mem_ring hx)) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθ₁M))
  have hR₁M : R₁ ≤ (M.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) := centerSubalgebra_le_restrictScalars hB₁M
  have hB₁E : B₁ ≤ (E₁.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) :=
    sup_le (fun x hx => E₁.algebraMap_mem ⟨x, C.mem_field_of_mem_ring hx⟩)
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mem_adjoin_simple_self K θ₁)))
  have hR₁E : R₁ ≤ (E₁.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) := centerSubalgebra_le_restrictScalars hB₁E
  have hsep₁ : IsSeparable K θ₁ := h₁.isSeparable hKR
  haveI : Algebra.IsSeparable K E₁ := (isSeparable_adjoin_iff_isSeparable _ _).2 fun x hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact hsep₁
  have hd0 : (derivative G).eval θ ≠ 0 := fun h0 => by
    have := h.2.2.2.2.1; rw [h0, map_zero] at this; exact zero_ne_one this
  have hsepE : IsSeparable E₁ θ :=
    isSeparable_of_simple_root h.1 (fun i => ⟨⟨G.coeff i, hR₁E (h.2.1 i)⟩, rfl⟩) h.2.2.2.1 hd0
  have hsep : IsSeparable K θ := IsSeparable.of_algebra_isSeparable_of_isSeparable (F := K) hsepE
  haveI : FiniteDimensional K M := finiteDimensional_adjoin fun x hx => by
    rcases hx with rfl | hx
    · exact hsep₁.isIntegral
    · rw [Set.mem_singleton_iff.1 hx]; exact hsep.isIntegral
  haveI : Algebra.IsSeparable K M := (isSeparable_adjoin_iff_isSeparable _ _).2 fun x hx => by
    rcases hx with rfl | hx
    · exact hsep₁
    · rw [Set.mem_singleton_iff.1 hx]; exact hsep
  obtain ⟨P₁, hP₁c, hP₁1, hP₁β⟩ := exists_polynomial_separating_isHenselRoot hRle C.centerSubalgebra_ring h₁
  obtain ⟨P₂, hP₂c, hP₂1, hP₂β⟩ := exists_polynomial_separating_isHenselRoot hR₁le (centerSubalgebra_centerSubalgebra B₁) h
  obtain ⟨H, hHB, hH1, hHc⟩ :=
    exists_common_denominator_valuation_eq_one G.coeff G.natDegree h.2.1 fun i hi => coeff_eq_zero_of_natDegree_lt hi
  obtain ⟨H₂, hH₂B, hH₂1, hH₂c⟩ :=
    exists_common_denominator_valuation_eq_one P₂.coeff P₂.natDegree hP₂c fun i hi => coeff_eq_zero_of_natDegree_lt hi
  have hθ₁int : IsIntegral C.R θ₁ := h₁.isIntegral
  have hB₁int : ∀ x ∈ B₁, IsIntegral C.R x := fun x hx => by
    obtain ⟨d, hd, rfl⟩ := mem_sup_adjoin_singleton_iff.1 hx
    exact isIntegral_eval_of_isIntegral_coeff C (fun i => isIntegral_of_mem C (hd i)) hθ₁int
  have hHθ : IsIntegral C.R (H * θ) := by
    refine isIntegral_of_monic_root C ((monic_scaleRoots_iff H).2 h.1) (fun i => ?_)
      (scaleRoots_eval₂_eq_zero (RingHom.id Ω) h.2.2.2.1)
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i G.natDegree with hi | hi | hi
    · obtain ⟨m, hm⟩ : ∃ m, G.natDegree - i = m + 1 := ⟨G.natDegree - i - 1, by omega⟩
      rw [hm, pow_succ, ← mul_assoc, mul_right_comm, mul_comm (G.coeff i) H]
      exact hB₁int _ (mul_mem (hHc i) (pow_mem hHB _))
    · rw [hi, Nat.sub_self, pow_zero, mul_one, ← leadingCoeff, h.1.leadingCoeff]; exact isIntegral_one
    · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]; exact isIntegral_zero
  set m := P₂.natDegree with hmdef
  set D := H₂ * H ^ m with hDdef
  have hDB : D ∈ B₁ := mul_mem hH₂B (pow_mem hHB _)
  have hD1 : w D = 1 := by rw [hDdef, map_mul, map_pow, hH₂1, hH1, one_pow, mul_one]
  have hE₀ : D * P₂.eval θ = ∑ i ∈ Finset.range (m + 1), (H₂ * P₂.coeff i * H ^ (m - i)) * (H * θ) ^ i := by
    rw [eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have : H ^ m = H ^ (m - i) * H ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
    rw [hDdef, this]; ring
  have hE₀int : IsIntegral C.R (D * P₂.eval θ) := by
    rw [hE₀]
    refine (mem_integralClosure_iff _ _).1 (Subalgebra.sum_mem _ fun i _ => (mem_integralClosure_iff _ _).2 ?_)
    exact (hB₁int _ (mul_mem (hH₂c i) (pow_mem hHB _))).mul (hHθ.pow i)
  obtain ⟨d, hd, hDd⟩ := mem_sup_adjoin_singleton_iff.1 hDB
  set D₀ := d.eval θ₀₁ with hD₀
  have hD₀R : D₀ ∈ C.R := eval_mem_of_coeff_mem hd h₁.2.2.1
  have hDD₀ : w (D - D₀) < 1 := by
    rw [hDd]
    exact lt_of_le_of_lt (valuation_eval_sub_le (fun i => C.valuation_le_one (hd i)) hθ₁1 (C.valuation_le_one h₁.2.2.1)) h₁.2.2.2.2.2
  have hD₀1 : w D₀ = 1 := by
    have : D₀ = D + (D₀ - D) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_sub_swap, hD1]; exact hDD₀), hD1]
  have hD₀0 : D₀ ≠ 0 := fun h0 => by rw [h0, map_zero] at hD₀1; exact zero_ne_one hD₀1
  have hD₀i : D₀⁻¹ ∈ C.R := by rw [← C.centerSubalgebra_ring]; exact inv_mem_centerSubalgebra (le_centerSubalgebra _ hD₀R) hD₀1
  set E := D * P₂.eval θ * D₀⁻¹ with hEdef
  have hEint : IsIntegral C.R E := hE₀int.mul (isIntegral_of_mem C hD₀i)
  have hP₂M : P₂.eval θ ∈ M := eval_mem_of_coeff_mem (R := (M.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) (fun i => hR₁M (hP₂c i)) hθM
  have hD₀M : D₀⁻¹ ∈ M := hKM _ (C.mem_field_of_mem_ring hD₀i)
  have hEM : E ∈ M := mul_mem (mul_mem (hB₁M hDB) hP₂M) hD₀M
  have hE1 : w (E - 1) < 1 := by
    have e : E = (D * D₀⁻¹) * P₂.eval θ := by rw [hEdef]; ring
    have h2 : w (D * D₀⁻¹ - 1) < 1 := by
      have : D * D₀⁻¹ - 1 = (D - D₀) * D₀⁻¹ := by field_simp
      rw [this, map_mul, map_inv₀, hD₀1, inv_one, mul_one]; exact hDD₀
    rw [e]; exact valuation_mul_sub_one_lt_one h2 hP₂1
  set e₁ := P₁.eval θ₁ with he₁
  have he₁M : e₁ ∈ M := eval_mem_of_coeff_mem (R := (M.restrictScalars k).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w)) (fun i => hKM _ (C.mem_field_of_mem_ring (hP₁c i))) hθ₁M
  have he₁int : IsIntegral C.R e₁ := isIntegral_eval_of_isIntegral_coeff C (fun i => isIntegral_of_mem C (hP₁c i)) hθ₁int
  set Θ : M := ⟨e₁ * E, mul_mem he₁M hEM⟩ with hΘ
  have hΘint : IsIntegral C.R (Θ : Ω) := he₁int.mul hEint
  have hΘ1 : w ((Θ : Ω) - 1) < 1 := valuation_mul_sub_one_lt_one hP₁1 hE1
  have hρ : ∀ ρ : M →ₐ[K] Ω, ρ ≠ M.val → w (ρ Θ) < 1 := by
    intro ρ hρ
    have hconj : ∀ x : M, IsIntegral C.R (x : Ω) → w (ρ x) ≤ 1 := fun x hx => by
      refine valuation_le_one_of_isIntegral hRle (isIntegral_of_aeval_minpoly_eq_zero C hx ?_)
      have e : minpoly K (x : Ω) = minpoly K x := minpoly.algHom_eq M.val M.val.injective x
      rw [e, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hsplit : ρ Θ = ρ ⟨e₁, he₁M⟩ * ρ ⟨E, hEM⟩ := by rw [← map_mul]; rfl
    have hρθ₁ : G₁.eval (ρ ⟨θ₁, hθ₁M⟩) = 0 := by
      have := algHom_apply_eq_eval ρ (fun i => C.mem_field_of_mem_ring (h₁.2.1 i)) ⟨θ₁, hθ₁M⟩ 0 (by simp [h₁.2.2.2.1])
      rw [map_zero] at this; exact this.symm
    have hρe₁ : ρ ⟨e₁, he₁M⟩ = P₁.eval (ρ ⟨θ₁, hθ₁M⟩) :=
      algHom_apply_eq_eval ρ (fun i => C.mem_field_of_mem_ring (hP₁c i)) ⟨θ₁, hθ₁M⟩ _ rfl
    rw [hsplit, map_mul]
    by_cases h1 : ρ ⟨θ₁, hθ₁M⟩ = θ₁
    · have hfixB : ∀ x (hx : x ∈ B₁), ρ ⟨x, hB₁M hx⟩ = x := fun x hx => by
        obtain ⟨d', hd', hx'⟩ := mem_sup_adjoin_singleton_iff.1 hx
        rw [algHom_apply_eq_eval ρ (fun i => C.mem_field_of_mem_ring (hd' i)) ⟨θ₁, hθ₁M⟩ ⟨x, hB₁M hx⟩ hx', h1, ← hx']
      have hfixR : ∀ x (hx : x ∈ R₁), ρ ⟨x, hR₁M hx⟩ = x := fun x hx => by
        obtain ⟨g, hg, h', hh', hh1, hgh⟩ := id hx
        have : (⟨x, hR₁M hx⟩ : M) = ⟨g, hB₁M hg⟩ / ⟨h', hB₁M hh'⟩ := Subtype.ext (by simp [hgh])
        rw [this, map_div₀, hfixB g hg, hfixB h' hh', hgh]
      have hθne : ρ ⟨θ, hθM⟩ ≠ θ := by
        intro h2; apply hρ; apply adjoin_algHom_ext; intro x hx
        rcases hx with rfl | hx
        · exact h1
        · obtain rfl := Set.mem_singleton_iff.1 hx; exact h2
      have hroot : G.eval (ρ ⟨θ, hθM⟩) = 0 := by
        have := algHom_eval_eq_of_coeff_mem_of_apply_coeff_eq ρ (fun i => ⟨hR₁M (h.2.1 i), hfixR _ (h.2.1 i)⟩) ⟨θ, hθM⟩ 0
          (by simp [h.2.2.2.1])
        rw [map_zero] at this; exact this.symm
      have hρE : ρ ⟨E, hEM⟩ = D * P₂.eval (ρ ⟨θ, hθM⟩) * D₀⁻¹ := by
        have e : (⟨E, hEM⟩ : M) = ⟨D, hB₁M hDB⟩ * ⟨P₂.eval θ, hP₂M⟩ * ⟨D₀⁻¹, hD₀M⟩ := Subtype.ext rfl
        have hD₀fix : ρ ⟨D₀⁻¹, hD₀M⟩ = D₀⁻¹ := hfixB _ (le_sup_left (a := C.R) hD₀i)
        rw [e, map_mul, map_mul, hfixB D hDB, hD₀fix,
          algHom_eval_eq_of_coeff_mem_of_apply_coeff_eq ρ (fun i => ⟨hR₁M (hP₂c i), hfixR _ (hP₂c i)⟩) ⟨θ, hθM⟩ _ rfl]
      have hlt : w (ρ ⟨E, hEM⟩) < 1 := by
        rw [hρE, map_mul, map_mul, hD1, one_mul, map_inv₀, hD₀1, inv_one, mul_one]
        exact hP₂β _ hroot hθne
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hconj _ he₁int)) hlt
    · have hlt : w (ρ ⟨e₁, he₁M⟩) < 1 := by rw [hρe₁]; exact hP₁β _ hρθ₁ h1
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hconj _ hEint)) hlt
  obtain ⟨hHΘ, hKΘ⟩ := isHenselRoot_minpoly_and_adjoin_eq hN C M Θ hΘint hΘ1 hρ
  obtain ⟨CΘ, hCΘR, -⟩ := hU K _ C _ 1 Θ rfl hHΘ
  have hMeq : ∀ x ∈ M, x ∈ (K ⊔ k⟮(Θ : Ω)⟯ : IntermediateField k Ω) := by
    intro x hx
    rw [← restrictScalars_adjoin_eq_sup, hKΘ]; exact hx
  have hRΘ : C.R ≤ CΘ.R := by rw [hCΘR]; exact le_sup_left.trans (le_centerSubalgebra _)
  have hθ₁Θ : θ₁ ∈ CΘ.R := hN _ CΘ θ₁ (hMeq θ₁ hθ₁M) (h₁.mono hRΘ).isIntegral
  have hR₁Θ : R₁ ≤ CΘ.R := centerSubalgebra_le CΘ (sup_le hRΘ (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθ₁Θ)))
  have hθΘ : θ ∈ CΘ.R := hN _ CΘ θ (hMeq θ hθM) (h.mono hR₁Θ).isIntegral
  rw [hCΘR] at hθΘ
  exact centerSubalgebra_sup_adjoin_subset_localHenselization hHΘ hθΘ

end PrimitiveHenselRoot
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
