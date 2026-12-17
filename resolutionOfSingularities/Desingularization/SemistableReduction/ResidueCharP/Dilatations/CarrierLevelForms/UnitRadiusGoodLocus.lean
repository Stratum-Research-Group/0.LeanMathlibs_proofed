import Desingularization.SemistableReduction.ResidueCharP.Dilatations.MinimalStratumCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelPointsLocal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StableIdealNorm
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PointValuationSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ValuationSubalgebras
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogSubmersiveChains
noncomputable section
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K]

theorem dominates_of_dominates_of_dominates {O R R' : Subalgebra vk.integer K} (h1 : Dominates O R) (h2 : Dominates R R') : Dominates O R' :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_of_mem_variety [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {S R₁ R₂ : Subalgebra vk.integer K} (hS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra S)
    (h1 : R₁ ∈ W) (h2 : R₂ ∈ W) (d1 : Dominates S R₁) (d2 : Dominates S R₂) : R₁ = R₂ := by
  obtain ⟨O, hO, hOS⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_isValuationSubalgebra_dominates hS
  exact hW.2 R₁ h1 R₂ h2 O hO (dominates_of_dominates_of_dominates hOS d1) (dominates_of_dominates_of_dominates hOS d2)

theorem le_of_mem_spec_of_subalgebra {A R : Subalgebra vk.integer K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem isLocalSubalgebra_of_mem_variety [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R : Subalgebra vk.integer K} (hR : R ∈ W) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hX⟩, -⟩ := hW
  rw [hX] at hR
  obtain ⟨affineChart, -, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.isLocalSubalgebra_of_mem_spec hB hRA
end

end Desingularization.SemistableReduction.LevelIdeals
