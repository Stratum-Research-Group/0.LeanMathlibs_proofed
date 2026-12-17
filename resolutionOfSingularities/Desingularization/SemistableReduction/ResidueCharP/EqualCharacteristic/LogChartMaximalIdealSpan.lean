import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MaximalIdealOfLogChart
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

theorem logChartMaximalIdealSpan_of_specLocalization (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.LogChartMaximalIdealSpan vk := by
  intro K _ _ π A r c d e Q y W a₀ hLC p hp s g hg hgen
  obtain ⟨hA, -, ⟨hPA, hEt⟩, hLI, -⟩ := hLC
  have hR : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  have hloc : span (localizationAt A p) (nonunitsIn (localizationAt A p)) = nonunitsIn (localizationAt A p) :=
    hB.nonU_add (hB.pt ⟨A, hA, hR⟩).1
  have hPR : monoidTermAlgebra (vk := vk) e Q y W ≤ localizationAt A p := hPA.trans (LogChartsNearGoodPoints.le_of_mem_spec hB hR)
  have hL : LogMonomialsLinearIndependent (k := k) e Q y W := hLI
  apply Set.Subset.antisymm
  · intro x hx
    have h1 := LocalizationAtUnits.nonunitsIn_subset_span_of_isEtaleInclusion hB hPA hEt hA hR hx
    simp only [span, SetLike.mem_coe] at h1 ⊢
    refine (Submodule.span_le.2 ?_) h1
    rintro z ⟨hzP, hzN⟩
    exact LocalizationAtUnits.mem_span_nonunit_terms_of_mem_nonunitsIn hL hPR hloc g hg hgen hzP hzN
  · intro x hx
    rw [← hloc]
    refine LocalizationAtUnits.span_mono ?_ hx
    rintro z (⟨a, ha, hna, rfl⟩ | ⟨-, hzN⟩)
    · exact ⟨hPR (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))), hna⟩
    · exact hzN

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
