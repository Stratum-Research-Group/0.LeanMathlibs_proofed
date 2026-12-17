import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleAppendVariables
import Desingularization.SemistableReduction.GoodOpenLoci.SpecializedParameter
open IntermediateField MvPolynomial Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem norm_algebraMap_le_one (hB : LargeField k Ω) (c : k) : ‖algebraMap k Ω c‖ ≤ 1 := by
  by_cases h : c = 0
  · simp [h]
  · exact (hB.triv c h).le

theorem polynomialConstants_mem_adjoinTuple_gaussVariables (Z : LaterGaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (i : Fin X.e) :
    polynomialConstants Z j c i ∈ (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubalgebra := by
  have hu0 : Y.u ∈ adjoinTuple K ![Y.u] :=
    (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)
  have hu : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple _ Z.b) hu0
  have hb : Z.b j ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
    (le_sup_right : adjoin _ _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (subset_adjoin _ _ ⟨j, rfl⟩)
  have hd : Z.b j / Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := div_mem hb hu
  exact Desingularization.SemistableReduction.OneParameterFlows.UnitBallValuation.aeval_mem _ hd (c i)

theorem isGaussTuple_parameterValues_polynomialConstants (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (parameterValues Y (polynomialConstants Z j c)) 1 := by
  set L := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  let t : Fin (N + X.e) → L := Fin.append (fun _ => 0) fun i => -⟨polynomialConstants Z j c i, polynomialConstants_mem_adjoinTuple_gaussVariables Z j c i⟩
  have h := Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension.isGaussTuple_add_of_norm_le (isGaussTuple_append_pushVariables Z hG) t (fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [t]
    · simp only [t, Fin.append_right, Pi.one_apply, NNReal.coe_one, IntermediateField.coe_neg, norm_neg]
      exact norm_polynomialConstants_le_one hB.triv Z hj c j)
  have e : parameterValues Y (polynomialConstants Z j c) = fun i => Fin.append a Y.s' i + (t i : Ω) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [parameterValues, t]
    · simp [parameterValues, t, sub_eq_add_neg]
  rw [e]
  exact h

end
end ChartExtension
end Desingularization.SemistableReduction.EquivariantActions
