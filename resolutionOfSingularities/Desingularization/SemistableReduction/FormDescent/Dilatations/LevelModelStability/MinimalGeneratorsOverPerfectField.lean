import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MinimalGenerators
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FunctionFieldResidueMap
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization

universe u

theorem exists_minGen_of_perfectBaseField {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb]
    (hCB : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.CutConsequencesOfHorizontal g.vE) : ExistsMinGenOfCut g := by
  intro A ξ c hξ hπξ h
  obtain ⟨K', _, _, ρ, hρ, -⟩ := existsFunctionFieldResidueMap g A ξ hξ hπξ
  obtain ⟨⟨s, -, -, hch, hW⟩, -⟩ := A.F.var
  have hξ' : ξ ∈ ⋃ A₀ ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₀ := hW ▸ hξ
  simp only [Set.mem_iUnion] at hξ'
  obtain ⟨A₀, hA₀, hξA₀⟩ := hξ'
  have hess : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsEssentiallyFiniteType ξ := ⟨A₀, (hch A₀ hA₀).1, (hch A₀ hA₀).2.1, hξA₀⟩
  have hloc : IsLocalRing ξ := by
    obtain ⟨p, hp, rfl⟩ := hξA₀
    exact isLocalRing_localizationAt hp
  obtain ⟨C, b, hsnc, hr, hcl⟩ := h
  set y : Fin c → A.K := fun l => C.y (b l) with hy
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ ξ = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
    ext f
    constructor
    · rintro ⟨-, h⟩
      exact h le_rfl
    · intro h
      exact ⟨h.1, fun _ => h⟩
  have h2 : Set.range (fun i => (C.e i : A.K)) = ∅ := by
    rw [Set.range_eq_empty_iff, hr]
    infer_instance
  have hN : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ =
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Set.range (Fin.elim0 : Fin 0 → A.K) ∪ Set.range y) := by
    rw [← h1, hcl, h2, Set.empty_union, Set.range_eq_empty (Fin.elim0 : Fin 0 → A.K),
      Set.empty_union]
  have hm := (hCB A.F.π ξ ξ ρ 0 c hess (mem_spec_self ξ) hρ ⟨C, b, hsnc, hr, hcl⟩
    hπξ).2.2.2.2.2 Fin.elim0 y hN
  rw [Fin.elim0_append] at hm
  exact ⟨y, isMinimalGeneratingSystem_of_comp_equiv y (finCongr (Nat.zero_add c)) hm⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
