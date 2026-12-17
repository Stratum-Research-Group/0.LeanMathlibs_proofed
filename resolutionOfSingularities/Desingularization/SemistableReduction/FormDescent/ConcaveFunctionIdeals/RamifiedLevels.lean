import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FunctionFieldFormOfUniformizerPow
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem ramifiedLevelExists : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.RamifiedLevelExists.{u} := by
  intro p _ kk _ _ _ g h K _ _ L₂₀ L₂ c hL₂ hc
  obtain ⟨L₀, hpow, hE⟩ := PolyhedralComplexOfStrata.exists_discreteSubfield_uniformizer_pow_eq g L₂₀ c hc
  have hex := fun i => PolyhedralComplexOfStrata.exists_functionFieldForm_of_uniformizer_pow_eq (L₂ i) L₀ c hc (by rw [hpow, ← hL₂ i]) (by rw [hE, ← hL₂ i])
  choose L h1 h2 h3 using hex
  exact ⟨L₀, L, h2, h1, hpow, hE, h3⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
