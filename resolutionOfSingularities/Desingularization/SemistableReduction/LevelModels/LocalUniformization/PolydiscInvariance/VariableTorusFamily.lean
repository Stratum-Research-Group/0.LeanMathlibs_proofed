import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RationalPreimage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenamingVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
universe u

theorem variableTorusIsFamily_of_gaussExtensionProperties (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hG : GaussExtensionProperties vk)
    (hML : NormBoundOfNonunitsAtLocalization vk) : VariableTorusIsFamily vk := by
  intro K K' _ _ _ _ s η η' i v c R₀ S₀ b τ' hV hg hc hR _ hE hcen _ hfr hSR hlev hi hv
  have hR' : η'.R = ⊤ := ((hG.top hV hg (fun a => (hc a).1)).1).2 hR
  obtain ⟨R₀', hBle, hLoc', hCen', hM', hE', hmin⟩ := exists_minimal_hasCenter_extension_adjoin hML hV hg hc hR hR' R₀ hcen hE
  obtain ⟨L₀, hL₀, hL₀c⟩ := ExtensionFixing.mapsFieldOfDefinitionToPowerSeries_of_isVariableTorus hlev hV (b := b) (τ := τ') ⟨hi, hv⟩
  have hL : MapsFieldOfDefinitionToPowerSeries vk (compRenameFinOne τ') := ⟨L₀, hL₀, fun f hf d => by rw [coeff_compRenameFinOne]; exact hL₀c f hf _⟩
  have hid : ∀ f, constantCoeff (compRenameFinOne τ' f) = f := constantCoeff_compRenameFinOne hi hv hV
  have hT : compRenameFinOne τ' 1 = C 1 := by rw [map_one, map_one]
  have hfix : IsInvariantUnderUnitPolydisc η' (compRenameFinOne τ') :=
    hG.tor (compRenameFinOne τ') hV hg (fun a => (hc a).1.le) (compRenameFinOne_map_eq_C hi hv) (scalesByUnit_bot_compRenameFinOne hi hv)
  have hS'B : Algebra.adjoin vk.integer (i '' (S₀ : Set K) ∪ Set.range v) ≤
      Algebra.adjoin vk.integer (i '' (R₀ : Set K) ∪ Set.range v) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hSR))
  refine ⟨compRenameFinOne τ', hid, hT, hL, R₀', fun f d => coeff_compRenameFinOne τ' f d, hLoc', hCen', hM', hE', ⟨fun f => composeExpansions_compRenameFinOne_eq_subst hi hv hV f,
    by rw [η'.one], hfix, isFractionSubalgebra_of_isPurelyTranscendentalBy i v hV S₀ hfr _ (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
      (fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)),
    isInHenselization_of_mem_polynomialSubalgebra _ R₀' _ (hS'B.trans hBle) (compRenameFinOne_mem_polynomialSubalgebra_adjoin hi hv S₀) ⟨L₀, hL₀⟩⟩,
    fun x hx => hBle (Algebra.subset_adjoin (Or.inl hx)), fun a => hBle (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)),
    hmin, fun R => ⟨mapsCoeffsInto_compRenameFinOne_iff τ' R, fun m => scalesByUnit_compRenameFinOne_iff τ' R m⟩, ?_⟩
  intro Ω _ _ _ _ N P' L' a l g _ _ _ hgi hgv
  exact represents_compRenameFinOne hi hv hR' hV hfix P' a l g hgi hgv

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
