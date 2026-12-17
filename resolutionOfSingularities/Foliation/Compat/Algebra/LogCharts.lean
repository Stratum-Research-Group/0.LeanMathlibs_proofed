import Foliation.Compat.Resolution.PerfectBaseField
import Foliation.Compat.Algebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def LogOrderLE (π : IdealSheaf k K) (R : Subalgebra k K) (I : Set K) (n : ℕ) : Prop :=
  HasLogTaylorExpansion π R fun _ τ => ∃ f ∈ I, ∃ d, d.degree ≤ n ∧ IsUnitIn R (coeff d (τ f))
end
section
variable (k : Type u) [Field k]
def InvariantOpenCoveredByHomogeneousBasicOpens : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : TorusGrading k K j) (A : Subalgebra k K)
  (U : Model k K), IsAffineChart A → G.IsInvariant A → IsOpenSubspace U (spec A) →
  (∀ σ : K ≃ₐ[k] K, (∀ l, ∀ f ∈ G.pc l, ∃ c : k, σ f = algebraMap k K c * f) → ∀ R ∈ U,
    R.map (σ : K →ₐ[k] K) ∈ U) →
  ∀ R ∈ U, ∃ s ∈ A, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G s ∧ IsUnitIn R s ∧ spec (away A s) ⊆ U
end
