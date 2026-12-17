import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.TorusFamily
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace NormPreservingTorusAction
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isNormPreservingTorusAction_of_mul_one_add {L : IntermediateField k Ω} {m N M : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω} {c : Fin M → Ω}
    {g : Ω ≃ₐ[k] Ω} (i : Fin m) (l : Fin N) (hiso : ∀ z, ‖g z‖ = ‖z‖) (hfix : ∀ i, g (Fin.append a c i) = Fin.append a c i)
    (hL : ∀ f ∈ L, g f = f) (hbv : ∀ i', g (bv i') = if i' = i then bv i' * (1 + a l) else bv i') :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsNormPreservingTorusAction (L : Set Ω) (Set.range bv) a g := by
  refine ⟨hiso, fun i => by simpa using hfix (Fin.castAdd M i), hL, ?_⟩
  rintro _ ⟨i', rfl⟩
  rw [hbv i']
  split_ifs
  · exact Or.inr ⟨l, rfl⟩
  · exact Or.inl rfl

theorem isStable_of_isNormPreservingTorusAction (hTS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StableAtOfTorusComposite k Ω) (hStabilityProperties : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.StabilityProperties k Ω) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω]
    (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) {L : IntermediateField k Ω} {m N M : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω} {c : Fin M → Ω}
    (hN : 0 < N) {F : IntermediateField k Ω} (hF : F = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F)
    (hGac : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F.val (Fin.append a c) 1)
    (htor : ∀ i, ∃ (g : Ω ≃ₐ[k] Ω) (l : Fin N), (∀ z, ‖g z‖ = ‖z‖) ∧
      (∀ i, g (Fin.append a c i) = Fin.append a c i) ∧ (∀ f ∈ L, g f = f) ∧
      (∀ i', g (bv i') = if i' = i then bv i' * (1 + a l) else bv i') ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C (Fin.append a c) g) :
    ∀ g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsNormPreservingTorusAction (L : Set Ω) (Set.range bv) a g → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStable C a g := by
  subst hF
  have hGa := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.isGaussTuple_of_isGaussTuple_append _ hGac
  have key : ∀ g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsNormPreservingTorusAction (L : Set Ω) (Set.range bv) a g → (∀ i, g (Fin.append a c i) = Fin.append a c i) →
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C (Fin.append a c) g → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C a g := by
    intro g hg hfac hst
    have h3 := (hStabilityProperties (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) C N a g hGa hg.1 hg.2.1).2.2 M c g hN hGac fun f hf =>
      ⟨rfl, rfl, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.map_mem_henselization_of_isNormPreservingTorusAction hGa hg f hf).1, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.map_mem_henselization_of_isNormPreservingTorusAction hGa hg f hf).2⟩
    have h1 := (hStabilityProperties (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) C (N + M) (Fin.append a c) g hGac hg.1 hfac).1
    exact (hStabilityProperties (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) C N a g hGa hg.1 hg.2.1).1.1 (h3.1 (h1.2 hst))
  intro g hg
  have hst : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStableUnder C a g := by
    refine hTS hB L m bv N a C hN hGa (fun i => ?_) g hg (fun f hf => ?_)
    · obtain ⟨g', l, hiso, hfix, hL, hbv, hst'⟩ := htor i
      have hg' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.isNormPreservingTorusAction_of_mul_one_add i l hiso hfix hL hbv
      exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.torusFamily hGa g' hg', ⟨l, hL, hbv⟩, key g' hg' hfix hst'⟩
    · rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.image_henselization_eq_of_isNormPreservingTorusAction hGa hg]; exact ⟨f, hf, rfl⟩
  exact (hStabilityProperties (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) C N a g hGa hg.1 hg.2.1).1.2 hst

end NormPreservingTorusAction
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
