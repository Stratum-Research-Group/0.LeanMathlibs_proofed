import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def ChartExponentMemUnitFaceGroup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : k × (Fin r → ℤ)),
  IsLogChart π A e Q y W a₀ → ∀ R ∈ spec A, ∀ q : k × (Fin r → ℤ), q.1 ≠ 0 → IsUnitIn R (monomialTerm e q) →
  q.2 ∈ AddSubgroup.closure {a | ∃ b ∈ Q, b.1 ≠ 0 ∧ IsUnitIn R (monomialTerm e b) ∧ a = b.2}
end

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
def MonoidTermAlgebraIsIntegrallyClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (r c d : ℕ) (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ)))
  (y : Fin c → K) (W : Fin d → K), IsPolytopeMonoid vk Q → LogMonomialsLinearIndependent (k := k) e Q y W → IsIntegrallyClosed (monoidTermAlgebra (vk := vk) e Q y W)
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
