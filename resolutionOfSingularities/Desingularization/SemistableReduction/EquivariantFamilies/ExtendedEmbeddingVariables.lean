import Desingularization.SemistableReduction.EquivariantFamilies.NormNearOne
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleEssFiniteType
import Desingularization.SemistableReduction.StableCharts.ProductChartExistence
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem extendedEmbedding_eq_variables (Z : LaterGaussExtension Y) (j : Fin (Z.m + 1)) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = parameterAndGaussVariables Z j) :
    Z.Qb f = parameterAndGaussVariables Z j := by
  refine Fin.cases (motive := fun j => (f : Ω) = parameterAndGaussVariables Z j → Z.Qb f = parameterAndGaussVariables Z j) (fun hf => ?_)
    (fun i hf => ?_) j hf
  · have hu : Y.u ∈ adjoinTuple K ![Y.u] :=
      (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ f (by simpa [TowerExtensions.parameterAndGaussVariables] using hf.symm), Y.Q_u ⟨Y.u, hu⟩ rfl]
    simp [TowerExtensions.parameterAndGaussVariables]
  · rw [Z.Qb_b i f (by simpa [TowerExtensions.parameterAndGaussVariables] using hf)]
    simp [TowerExtensions.parameterAndGaussVariables]

theorem norm_laurentMonomial {ι : Type} [Fintype ι] (u : ι → Ω) (e : ι → ℤ) : ‖laurentMonomial u e‖ = ∏ i, ‖u i‖ ^ e i := by
  simp only [laurentMonomial, norm_prod, norm_zpow]

end Desingularization.SemistableReduction.EquivariantActions.ResidueTrdegNear
