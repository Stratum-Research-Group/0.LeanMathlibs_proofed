import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
section
variable (k : Type u) [Field k]
def UnitMonomialExponentMemUnitFaceGroup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsEtaleLogChart π A e Q y W a₀ → ∀ R ∈ Desingularization.LogRegularModels.spec A, ∀ a : Fin r → ℤ, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) →
  a ∈ AddSubgroup.closure {b | b ∈ Q ∧ Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e b)}
end

section
variable (k : Type u) [Field k]
def SaturatedMonoidAlgebraIsNormal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
  (y : Fin c → K) (W : Fin d → K), Q.FG → (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) →
  AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤ → MonomialsLinearIndependent (k := k) e Q y W → IsIntegrallyClosed (monomialSubalgebra (k := k) e Q y W)
end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
