import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LocalizationTransport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsLocalization_of_familyLemmas (L : AlgebraicLemmas vk) (FC : FamilyLemmas vk) : ExistsLocalization vk := by
  intro A J V hJ hV hne hinv
  have hXv : IsSeparatedVariety A.variety := A.F.var
  have hJCoherent : IsCoherentIdealSheaf A.variety J := hJ.1.1
  have hNv : IsSeparatedVariety (normalizedBlowup A.variety J) := (L.normalizedBlowup_properties.var hXv hJCoherent).1
  have hVv : IsSeparatedVariety V := L.var.openVar A.K V (normalizedBlowup A.variety J) hNv hV hne
  have hMod : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety J) := ⟨J, hJ.1, rfl⟩
  have hQ : A.F.IsAdmissibleIdeal V (pullback A.F.X A.F.π) :=
    L.model.pullbackIdealQuasiCoherent A.K A.j A.F (normalizedBlowup A.variety J) V A.F.π hMod hV (L.model.self A.F).2
  have hreg : ∀ R ∈ V, (1 : A.K) ∈ pullback A.F.X A.F.π R → HasLogCoordinates (pullback A.F.X A.F.π) R := by
    intro R hR h1
    have h2 := ((L.model.var hMod).2.2.2.2.2 R).1 ⟨hV.1 hR, h1⟩
    unfold HasLogCoordinates
    rw [L.idls.pull_self hXv A.F.idl h2.1]
    exact A.F.reg R h2.1 h2.2
  have hdom : ∀ R ∈ V, ∃ R₀ ∈ A.F.X, Dominates R R₀ := fun R hR => by
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hV.1 hR
    exact ⟨R₀, hR₀, hd⟩
  let F' := ExistsLocalization.localize A V hVv hinv hQ hreg hdom
  obtain ⟨-, c'', -, hsame⟩ := FC.chainLifts A.c (W := A.variety) (L.model.self A.F).1
    (ExistsLocalization.isOpenSubspace_self L.var hXv) A.F.inv J V hJ hV
  have hπ : ∀ R ∈ V, pullback F'.X F'.π R = pullback A.F.X A.F.π R := fun R hR =>
    L.idls.pull_self hVv hQ.1 hR
  refine ⟨F', ExistsLocalization.transport c'' rfl hπ, rfl, ⟨hJ, hV, rfl, fun _ _ => rfl, hsame⟩, ?_⟩
  intro R hR
  show IsPrincipalAt (pullback A.F.X A.F.π) R
  obtain ⟨R₀, hR₀, -, -, -, -, -, hsp, hd⟩ := hV.1 hR
  obtain ⟨g, hg⟩ := A.pp R₀ hR₀
  have hRl : CommutativeAlgebra.IsLocalSubalgebra R := ExistsLocalization.isLocalRing_of_mem L.base hVv hR
  refine ⟨g, ?_⟩
  rw [L.idls.pull_at hXv hR₀ hRl hd, hg, ExistsLocalization.span_span_singleton_of_le hd.1]
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
