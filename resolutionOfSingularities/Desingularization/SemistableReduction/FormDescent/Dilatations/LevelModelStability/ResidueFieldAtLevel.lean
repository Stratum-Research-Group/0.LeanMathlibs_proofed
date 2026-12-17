import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueLevel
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
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
universe u

theorem eventuallyHorizontalResidueFieldAtLevel_of_nonempty {kk : Type u} [Field kk] (g : RankOneBase kk) (hne : ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (FunctionFieldForm g A.K)) : EventuallyHorizontalResidueFieldAtLevel g := by
  intro A ξ hξ hn h1
  obtain ⟨L₀⟩ := hne A
  refine ⟨L₀, fun L _ => ?_⟩
  have hU := isUnitIn_uniformizer_of_one_mem_boundaryIdeal A hξ h1
  refine ⟨?_, fun h => hn (eq_top_of_restrictSubalgebra_eq_top L hU h), isUnitIn_uniformizerForm_of_isUnitIn_uniformizer L hU⟩
  obtain ⟨⟨s, -, -, -, hW⟩, -⟩ := A.F.var
  have hξ' : ξ ∈ ⋃ A₀ ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₀ := hW ▸ hξ
  simp only [Set.mem_iUnion] at hξ'
  obtain ⟨A₀, -, p, hp, rfl⟩ := hξ'
  have := isLocalRing_restrictSubalgebra_localizationAt L hp
  obtain ⟨ResField, i1, i2, ρ, hρ⟩ := exists_residueMap (vk := L.valuation) (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₀ p)) (fun c => by
    show L.incl (algebraMap L.E L.FormField c) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₀ p
    rw [L.compat]; exact algebraMap_mem_of_isUnitIn_uniformizer _ hU _)
  exact ⟨⟨ResField, ρ, hρ⟩⟩

theorem eventuallyClosureIdealStrictlyStable_of_isAdmissibleLevel {kk : Type u} [Field kk] (g : RankOneBase kk) (hEx : ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, EventuallyLarge fun L : FunctionFieldForm g A.K => IsAdmissibleLevel A L) : EventuallyClosureIdealStrictlyStable g := by
  intro A ξ hM hξ hs
  obtain ⟨L₀, hL₀⟩ := hEx A
  refine ⟨L₀, fun L hL => ?_⟩
  rintro S ⟨R, hR, rfl⟩ p hp f hf d
  have hp' : p = A.c.tor := by
    rcases hp with h | ⟨m, hm, -⟩
    · exact h
    · rw [hM] at hm; exact absurd hm (List.not_mem_nil)
  subst hp'
  obtain ⟨c, -, hc⟩ := (hL₀ L hL).tor f trivial d
  have hkR := hs R hR A.c.tor (Or.inl rfl)
  have hkξ := hs ξ hξ A.c.tor (Or.inl rfl)
  refine ⟨c, ⟨?_, fun hle => ?_⟩, hc⟩
  · show L.incl c ∈ R
    rw [hc]
    refine (hkR (L.incl f) ⟨hf.1, fun hRξ => ?_⟩ d).1
    exact (mem_nonunitsIn_restrictSubalgebra_iff L ξ f).1 (hf.2 fun x hx => hRξ hx)
  · rw [mem_nonunitsIn_restrictSubalgebra_iff, hc]
    have h1 : L.incl f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := (mem_nonunitsIn_restrictSubalgebra_iff L ξ f).1 (hf.2 hle)
    exact (hkξ (L.incl f) ⟨h1.1, fun _ => h1⟩ d).2 le_rfl

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
