import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationPrimitiveElement
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationPrimitiveElement

theorem henselizationGeneratedByHenselRoot_of_isAdmissibleBase {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsAdmissibleBase k Ω w) (hHBasic : HenselizationIsImmediateField k Ω w) :
    HenselizationGeneratedByHenselRoot k Ω w := by
  intro F s hs
  obtain ⟨c, hc, hcs⟩ := exists_primitive_element_henselization hHBasic F s hs
  by_cases hcF : c ∈ F
  · have h1h : (1 : Ω) ∈ henselization w F := (hHBasic F).2.1 (one_mem F)
    have hr : ∀ r ∈ ((minpoly F (1 : Ω)).map (algebraMap F Ω)).roots, r ≠ 1 → w r < 1 := by
      intro r hr hr1
      rw [minpoly.one, Polynomial.map_sub, map_X, Polynomial.map_one, ← C_1, roots_X_sub_C] at hr
      exact absurd (Multiset.mem_singleton.1 hr) hr1
    obtain ⟨A, G, θ₀, hfg, hAF, hA1, hR, hG⟩ := exists_fg_subalgebra_root_minpoly_of_valuation_eq_one hw F 1 h1h (map_one w) hr
    refine ⟨A, G, θ₀, 1, hfg, hAF, hA1, hR, h1h, hG, fun x hx => ?_⟩
    exact (sup_le le_sup_left (adjoin_simple_le_iff.2 ((le_sup_left : F ≤ F ⊔ k⟮(1 : Ω)⟯) hcF)))
      (hcs x hx)
  · obtain ⟨Z, hZ, h1, hr, hcZ⟩ := exists_generator_valuation_one_other_roots_lt_one hHBasic F c hc hcF
    obtain ⟨A, G, θ₀, hfg, hAF, hA1, hR, hG⟩ := exists_fg_subalgebra_root_minpoly_of_valuation_eq_one hw F Z hZ h1 hr
    exact ⟨A, G, θ₀, Z, hfg, hAF, hA1, hR, hZ, hG, fun x hx =>
      (sup_le le_sup_left (adjoin_simple_le_iff.2 hcZ)) (hcs x hx)⟩

theorem henselizationProperties_of_isAdmissibleBase {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsAdmissibleBase k Ω w)
    (hHBasic : HenselizationIsImmediateField k Ω w) (hHensel1 : HenselNewtonUnivariate k Ω w) (hHIso : HenselizationIsConjugateInvariant k Ω w)
    (hIsoUp : ConjugateInvariantHenselianIntegral k Ω w) : ValuationChartsAndHenselization.HenselizationProperties k Ω w := by
  intro F
  refine ⟨?_, hIsoUp F, ?_, ?_⟩
  · obtain ⟨⟨E, hE⟩, -, -, hEp⟩ := hHBasic F
    exact ⟨E, hE, hHIso F E hE, (hEp E hE).1⟩
  · intro G θ₀ h1 h2 h3 h4
    obtain ⟨θ, ha, hb, hc, -⟩ := hHensel1.1 F G θ₀ h1 h2 h3 h4
    exact ⟨θ, ha, hb, hc⟩
  · intro s hs
    obtain ⟨A, G, θ₀, θ, -, hAF, hA1, hR, -, -, hsθ⟩ := henselizationGeneratedByHenselRoot_of_isAdmissibleBase hw hHBasic F s hs
    exact ⟨A, G, θ₀, θ, hAF, hA1, hR, hsθ⟩

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
