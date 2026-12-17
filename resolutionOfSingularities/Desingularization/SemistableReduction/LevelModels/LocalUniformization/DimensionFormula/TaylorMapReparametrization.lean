import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LinearPartOfSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

theorem taylorMapsDifferByReparam (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hTP : TaylorMapExistsUnique vk)
    (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk) : TaylorMapsDifferByReparam vk := by
  intro K _ _ π R hR hπ C C' τ τ' hτ hτ'
  classical
  obtain ⟨cc, hcc, hf⟩ := TaylorCoordinateChanges.exists_subst_eq_of_isLogTranslation hTP hTermMemMonomialsAndNonUnitIff hTaylorCoeffSpanOfMemRadical π R hR hπ C C' τ τ' hτ.1 hτ.2 hτ'.1 hτ'.2
  obtain ⟨cc', hcc', hf'⟩ := TaylorCoordinateChanges.exists_subst_eq_of_isLogTranslation hTP hTermMemMonomialsAndNonUnitIff hTaylorCoeffSpanOfMemRadical π R hR hπ C' C τ' τ hτ'.1 hτ'.2 hτ.1 hτ.2
  have ha : HasSubst cc := hasSubst_of_constantCoeff_zero fun s => (hcc s).2
  have ha' : HasSubst cc' := hasSubst_of_constantCoeff_zero fun s => (hcc' s).2
  have hid := TaylorCoordinateChanges.eq_X_of_subst_fixes_isTaylorMap C.e C.y C.W τ hτ (fun i => subst cc (cc' i))
    (fun i => constantCoeff_subst_eq_zero ha (fun s => (hcc s).2) (hcc' i).2)
    (fun f => by conv_lhs => rw [hf, hf']
                 rw [subst_comp_subst_apply ha' ha])
  have hcard : Fintype.card (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) = Fintype.card (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) := by
    have h1 := C.dim
    have h2 := C'.dim
    have : C.r + C.c + C.d = C'.r + C'.c + C'.d := by exact_mod_cast h1.symm.trans h2
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  exact ⟨cc, ⟨hcc, Fintype.equivOfCardEq hcard, TaylorCoordinateChanges.isUnitIn_det_linearPart_of_subst_inverse hSA R cc cc' hcc hcc' hid _⟩, hf⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
