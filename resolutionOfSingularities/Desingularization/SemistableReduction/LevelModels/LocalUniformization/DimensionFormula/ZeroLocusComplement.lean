import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.EquivariantVarietiesWithBoundary
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k : Type u} [Field k]

def ComplementOfOpenIsZeroLocus (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] {V W : ModelSpace vk K}, IsSeparatedVariety W → IsOpenSubspace V W → V.Nonempty →
    (∃ J, IsCoherentIdealSheaf W J ∧ ∀ R ∈ W, radical R (J R) = {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonunitsIn R'}) ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts V →
      ∃ J, IsCoherentIdealSheaf W J ∧ G.IsHomogeneousIdeal W J ∧ ∀ R ∈ W, radical R (J R) = {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonunitsIn R'}

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
