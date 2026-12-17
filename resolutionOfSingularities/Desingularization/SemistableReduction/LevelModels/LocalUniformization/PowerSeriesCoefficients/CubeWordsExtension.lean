import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeTorusPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusPresentation
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem cubeWordsExtend : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeWordsExtend vk := by
  intro A B i ι _ v N hc z' hz' R _ hdom l hl
  obtain ⟨l₀, rfl, hF⟩ := hl
  have hd := dominates_comap i hdom
  obtain ⟨l₀', hF', e, he, h1, h2⟩ := exists_lift_expansionOfList i v R z' hz' hd A.c.M B.c.M l₀ hc.lifts hF
  obtain ⟨e₀, s, he₀, hs, hdis, hτ, hτv⟩ := exists_torusPresentation_expansion_of_isCube A B i v N hc
  refine ⟨B.c.tor :: l₀', ⟨l₀', rfl, hF'⟩,
    (Sum.map e₀ e : Fin A.c.tor.N ⊕ (expansionOfList l₀).σ → Fin B.c.tor.N ⊕ (expansionOfList l₀').σ),
    (fun a => Sum.inl (s a) : ι → Fin B.c.tor.N ⊕ (expansionOfList l₀').σ),
    Sum.map_injective.mpr ⟨he₀, he⟩, fun a b h => hs (Sum.inl_injective h), ?_, ?_, ?_⟩
  · intro x a
    cases x with
    | inl x => exact fun h => hdis x a (Sum.inl_injective h)
    | inr x => exact fun h => Sum.inr_ne_inl h
  · intro f
    show composeExpansions B.c.tor.τ (expansionOfList l₀').τ (i f) = rename (Sum.map e₀ e) (map i.toRingHom (composeExpansions A.c.tor.τ (expansionOfList l₀).τ f))
    exact composeExpansions_map_eq_rename_map i.toRingHom he₀ he _ _ _ _ (map_zero _) hτ h1 f
  · intro a
    change composeExpansions B.c.tor.τ (expansionOfList l₀').τ (v a) = _
    rw [composeExpansions_eq_rename_inl_of_eq_C _ _ _ (map_zero _) (h2 a), hτv a, rename_eq_mvPowerSeriesRename Sum.inl_injective, map_mul, MvPowerSeries.rename_C,
      map_add, map_one, rename_X]
    rfl

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
