import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AdjoinInvUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_adjoinInvUnits (hB : SpecLocalizationProperties vk) (i : K →ₐ[k] K') {D R₀ : Subalgebra vk.integer K} {E : Subalgebra vk.integer K'}
    (hR₀ : R₀ ∈ spec D) (hDE : ∀ d ∈ D, i d ∈ E) {r : K} (hr : r ∈ R₀) : i r ∈ adjoinInvUnits i D R₀ E := by
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := ((hB.spec_iff.mp hR₀).2).2 r hr
  rw [map_div₀, div_eq_mul_inv]
  exact mul_mem (le_adjoinInvUnits i D R₀ E (hDE a ha)) (inv_map_mem_adjoinInvUnits i E hb hu)

theorem setOf_map_mem_valuations_eq_span (hB : SpecLocalizationProperties vk) (hIc : IntegralClosureOfIdealProperties vk) (i : K →ₐ[k] K') {D R₀ : Subalgebra vk.integer K} {E : Subalgebra vk.integer K'}
    {I : Set K'} (P : Subalgebra vk.integer K' → Set K') (W : Set (Subalgebra vk.integer K')) (S : Set K)
    (hR₀ : R₀ ∈ spec D) (hDE : ∀ d ∈ D, i d ∈ E) (hEc : ∀ y, i y ∈ E → y ∈ D) (hEn : IsNormal E)
    (hIE : I ⊆ E) (hW : ∀ O, O ∈ W ↔ IsValuationSubalgebra O ∧ adjoinInvUnits i D R₀ E ≤ O)
    (hP : ∀ O, IsValuationSubalgebra O → E ≤ O → P O = span O I)
    (hS : span D S = {d | d ∈ D ∧ i d ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal E I}) :
    {h | h ∈ R₀ ∧ ∀ O ∈ W, i h ∈ P O} = span R₀ S := by
  have hDR : D ≤ R₀ := ((hB.spec_iff.mp hR₀).2).1
  have hPW : ∀ O ∈ W, P O = span O I := fun O hO =>
    hP O ((hW O).1 hO).1 ((le_adjoinInvUnits i D R₀ E).trans ((hW O).1 hO).2)
  apply Set.Subset.antisymm
  · rintro h ⟨hh, hO⟩
    have h1 : i h ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal (adjoinInvUnits i D R₀ E) I := by
      rw [hIc.val]
      intro O hv hle
      have hOW : O ∈ W := (hW O).2 ⟨hv, hle⟩
      rw [← hPW O hOW]; exact hO O hOW
    rw [hIc.loc (isLocalizationOf_adjoinInvUnits i hDE)] at h1
    obtain ⟨t, ht, hu, hth⟩ := exists_unit_mul_mem_of_mem_span_adjoinInvUnits i hDE (hIc.span.1) h1
    have hE : i (t * h) ∈ E := by
      rw [map_mul]; exact (hIc.sub hEn hIE hth).1
    have hd : t * h ∈ D := hEc _ hE
    have hJ : t * h ∈ span D S := by rw [hS]; exact ⟨hd, by rw [map_mul]; exact hth⟩
    have hJ' : t * h ∈ span R₀ S := span_mono_subalgebra hDR hJ
    have e : h = t⁻¹ * (t * h) := by field_simp [hu.2.1]
    rw [e]; exact mul_mem_span hu.2.2 hJ'
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem s hs =>
      have hs' : s ∈ span D S := subset_span D S hs
      rw [hS] at hs'
      refine ⟨hDR hs'.1, fun O hO => ?_⟩
      rw [hPW O hO]
      exact hIc.val.1 hs'.2 O ((hW O).1 hO).1 ((le_adjoinInvUnits i D R₀ E).trans ((hW O).1 hO).2)
    | zero => exact ⟨zero_mem _, fun O hO => by rw [hPW O hO, map_zero]; exact zero_mem_span⟩
    | add y z _ _ hy hz =>
      exact ⟨add_mem hy.1 hz.1, fun O hO => by
        rw [hPW O hO, map_add]
        exact add_mem_span (by rw [← hPW O hO]; exact hy.2 O hO) (by rw [← hPW O hO]; exact hz.2 O hO)⟩
    | smul r y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨mul_mem r.2 hy.1, fun O hO => ?_⟩
      rw [hPW O hO, map_mul]
      refine mul_mem_span (((hW O).1 hO).2 (map_mem_adjoinInvUnits hB i hR₀ hDE r.2)) ?_
      rw [← hPW O hO]; exact hy.2 O hO

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
