import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.PositiveCharUniformization

theorem affineRingDescendsToIntermediateField (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) : AffineRingDescendsToIntermediateField k Ω w := by
  intro K A hA
  obtain ⟨hfg, hle, hK⟩ := hA
  let φ : K →ₐ[groundValuationRing k w] Ω := IsScalarTower.toAlgHom (groundValuationRing k w) K Ω
  have hinj : Function.Injective φ := fun a b h => Subtype.ext h
  have hAK : ∀ g ∈ A, g ∈ K := fun g hg => (hK g).2 ⟨g, hg, 1, A.one_mem, by rw [div_one]⟩
  have hmap : (A.comap φ).map φ = A := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      exact hf
    · intro g hg
      exact ⟨⟨g, hAK g hg⟩, hg, rfl⟩
  refine ⟨A.comap φ, Subalgebra.fg_of_fg_map _ φ hinj (by rw [hmap]; exact hfg),
    fun g hg => hle _ hg, ?_, fun g => ?_⟩
  · refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨g, hg, h, hh, hz⟩ := (hK z).1 z.2
    refine ⟨⟨⟨g, hAK g hg⟩, hg⟩, ⟨⟨h, hAK h hh⟩, hh⟩, ?_⟩
    apply Subtype.ext
    simp only [IntermediateField.coe_div]
    exact hz
  · exact ⟨fun hg => ⟨⟨g, hAK g hg⟩, hg, rfl⟩, fun ⟨f, hf, e⟩ => e ▸ hf⟩

end Desingularization.SemistableReduction.LevelSubrings
