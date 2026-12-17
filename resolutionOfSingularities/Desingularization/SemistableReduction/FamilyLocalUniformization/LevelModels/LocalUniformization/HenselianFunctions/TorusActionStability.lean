import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartTransport
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.isStableUnder_of_isTorusAction_of_exists (hTorStab : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StableAtOfTorusComposite k Ω) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {N : ℕ} {a : Fin N → Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b))
    (hN : 0 < N) (ha : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b).val a 1)
    (htor : ∀ i, ∃ Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b) a, Φ.IsTorusAction L b i ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C a Φ.g) :
    ∀ (Φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L b) a) i, Φ.IsTorusAction L b i → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C a Φ.g := by
  rintro Φ i ⟨l, hL, hb⟩
  refine hTorStab hB L m b N a C hN ha htor Φ.g ⟨Φ.iso, Φ.map_param, hL, ?_⟩ ?_
  · rintro _ ⟨i', rfl⟩
    rw [hb i']
    split_ifs
    · exact Or.inr ⟨l, rfl⟩
    · exact Or.inl rfl
  · intro f hf
    rw [← Φ.hens_eq]
    exact ⟨f, hf, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
