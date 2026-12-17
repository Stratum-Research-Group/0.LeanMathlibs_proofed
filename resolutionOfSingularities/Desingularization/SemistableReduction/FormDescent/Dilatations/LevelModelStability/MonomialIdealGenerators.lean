import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterIdealOffBoundary
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterLocalization
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.LevelIdeals.Dilatation
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem isSeparatedVariety_of_verticalSetting (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hN : NormalizedBlowupAtEveryLevel g) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K}
    {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField} {ξ : Subalgebra L.valuation.integer L.FormField} {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    (h : VerticalSetting A L 𝔰 G Y ξ φ) : IsSeparatedVariety Y :=
  (hV L.toDiscreteSubfieldOver).openVar _ Y _ ((hN L).var h.ok.var h.mod.idl).1 h.op ⟨ξ, h.memY⟩

theorem exists_monomialIdealGenerators_of_coherentStable [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hN : NormalizedBlowupAtEveryLevel g) (hH : MonomialIdealsCoherentStable g) : ExistsFiniteGenerators g := by
  intro X D hD hX
  have hY := Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.isSeparatedVariety_of_verticalSetting hV hN hX.set
  have ex : ∀ x : X.L.FormField, ∃ H : Set X.L.FormField, H.Finite ∧ (x ∈ D.monomialList → ∀ R ∈ X.Y, monomialMultipleIdeal X.L X.ξ x R ⊆ span R (H ∩ monomialMultipleIdeal X.L X.ξ x R) ∧
      span R (monomialMultipleIdeal X.L X.ξ x R) ⊆ monomialMultipleIdeal X.L X.ξ x R) := by
    intro x
    by_cases hx : x ∈ D.monomialList
    · obtain ⟨H, h1, h2⟩ := exists_finite_generators_of_isCoherentIdealSheaf hY (hH X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set x (hD.monomialList_subset_monomialsAtPoint x hx)).1
      exact ⟨H, h1, fun _ => h2⟩
    · exact ⟨∅, Set.finite_empty, fun h => absurd h hx⟩
  choose H hHf hH' using ex
  refine ⟨⋃ x ∈ {x | x ∈ D.monomialList}, H x, Set.Finite.biUnion (List.finite_toSet D.monomialList) fun x _ => hHf x, fun x hx R hR => ?_⟩
  obtain ⟨a1, a2⟩ := hH' x hx R hR
  apply Set.Subset.antisymm
  · intro f hf
    exact Submodule.span_mono (show H x ∩ monomialMultipleIdeal X.L X.ξ x R ⊆ (⋃ x ∈ {x | x ∈ D.monomialList}, H x) ∩ monomialMultipleIdeal X.L X.ξ x R from
      fun y hy => ⟨Set.mem_biUnion (show x ∈ {x | x ∈ D.monomialList} from hx) hy.1, hy.2⟩) (a1 hf)
  · intro f hf
    exact a2 (Submodule.span_mono (by intro y hy; exact hy.2) hf)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
