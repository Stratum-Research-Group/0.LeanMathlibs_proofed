import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialUnitFactorization
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TermMonomialNonUnit
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorExpansionStability
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TaylorCoeffSpanRadical
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

namespace ChartForm
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NonunitSubmodules

end ChartForm
open Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.ChartForm Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NonunitSubmodules

theorem monomialEqUnitMulTerm_of_taylorMapExistsUnique (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hTP : TaylorMapExistsUnique vk)
    (hTaylorCoeffSpan : TaylorCoeffSpanOfMemRadical vk) (hML : TaylorStableIdealEqSpanTerms vk) (hTermMemMonomialsNonUnit : TermMemMonomialsAndNonUnitIff vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) : MonomialEqUnitMulTerm vk := by
  intro K _ _ π R hpt C m hm
  obtain ⟨τ, h0, hτ, -⟩ := (hTP K π R hpt C).1 1
  have hR := UnitsWithCoefficients.hasCoeffsIn_of_isLogTranslation hTP hpt C τ h0 hτ
  have hcm := UnitsWithCoefficients.hasCoeffsIn_span_of_mem_monomials hSA hTaylorCoeffSpan hpt C τ h0 hτ hR hm
  have hI : ∀ f ∈ span R {m}, HasCoeffsIn (span R {m}) (τ f) :=
    UnitsWithCoefficients.hasCoeffsIn_span_of_mem_span hSA τ hR (T := {m}) (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hcm)
  have hSpanSubset : span R {m} ⊆ R := fun f hf => MonomialRadicals.mem_of_mem_span (Set.singleton_subset_iff.2 hm.1) hf
  have hgen := hML K π R hpt C τ (span R {m}) h0 hτ hSpanSubset (MonomialRadicals.span_span R {m}) hI
  have hmS : m ∈ span R (span R {m} ∩ {x | ∃ q ∈ C.monoid, q.1 ≠ 0 ∧ x = monomialTerm C.e q}) := by
    rw [← hgen]; exact MonomialRadicals.mem_span_singleton_self R m
  obtain ⟨s, ⟨-, q, hq, hq0, rfl⟩, hu⟩ := exists_isUnitIn_div_of_mem_span C hm.2.1 Set.inter_subset_left hmS
  exact ⟨q, hq, hq0, hu⟩

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
