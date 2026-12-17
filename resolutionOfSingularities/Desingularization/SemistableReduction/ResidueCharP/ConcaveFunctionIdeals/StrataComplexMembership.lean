import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FreeParameters
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ConcaveFunctionIdealCoherence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ModelsOfFormCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.BoundaryComponents

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.KnudsenMumfordWaterman Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
universe u

theorem eq_of_isUnitIn {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (π : IdealSheaf vk K) {S η : Subalgebra vk.integer K}
    (hSl : IsLocalSubalgebra S) (hη : η ∈ spec S) (hS : nonunitsIn S ⊆ radical S (nonunitsIn S ∩ monomials π S))
    (hu : ∀ m ∈ monomials π S, IsUnitIn η m ↔ IsUnitIn S m) : η = S := by
  have hηl : IsLocalSubalgebra η := (hB.spec_iff.1 hη).1
  have hle : S ≤ η := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.le_of_mem_spec hB hη
  have hdom : Dominates η S := by
    refine ⟨hle, fun x hx => ?_⟩
    obtain ⟨hxS, N, hN⟩ := hS hx
    have h1 : x ^ N ∈ span η (nonunitsIn η) := by
      refine Submodule.span_mono ?_ (MonomialGenerators.span_subset_of_le hle _ hN)
      rintro m ⟨hm1, hm2⟩
      exact ⟨hle hm1.1, fun h => hm1.2 ((hu m hm2).1 h)⟩
    rw [hB.nonU_add hηl] at h1
    refine ⟨hle hxS, fun hxu => h1.2 ?_⟩
    exact ⟨η.pow_mem hxu.1 N, pow_ne_zero N hxu.2.1, by rw [← inv_pow]; exact η.pow_mem hxu.2.2 N⟩
  obtain ⟨R0, -, huniq⟩ := hB.centre hηl hle
  rw [huniq η ⟨hη, le_rfl, fun _ h => h⟩, huniq S ⟨hB.self hSl, hdom⟩]

end Desingularization.SemistableReduction.LevelIdeals
