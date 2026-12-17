import Desingularization.SemistableReduction.EquivariantFamilies.PullbackRingIntegrallyClosed
import Desingularization.SemistableReduction.EquivariantFamilies.Specialization
import Desingularization.SemistableReduction.StableCharts.GaussBaseField
import Desingularization.SemistableReduction.StableCharts.NearExtensionGaussTuple
import Desingularization.SemistableReduction.StableCharts.ValueField
import Desingularization.SemistableReduction.StableCharts.IsometricGaussTuples
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem isGaussTuple_of_isGaussTuple_append (Z : LaterGaussExtension Y) (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 := by
  have h := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_comp_injective hG (Fin.castAdd_injective N X.e)
  have e1 : (Fin.append a Y.c ∘ Fin.castAdd X.e) = a := by
    funext i
    simp
  have e2 : ((1 : Fin (N + X.e) → ℝ≥0) ∘ Fin.castAdd X.e) = 1 := by
    funext i
    simp
  rw [e1, e2] at h
  exact h

theorem isGaussTuple_append_pushVariables (Z : LaterGaussExtension Y) (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.s') 1 := by
  have ha := isGaussTuple_of_isGaussTuple_append Z hG
  have hK : IsGaussTuple (normValuation Ω) K.val a 1 :=
    Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le ((le_sup_left : K ≤ adjoinTuple K ![Y.u]).trans le_sup_left) ha
  have hF := isGaussTuples (X := X) (Y := Y) Z hK
  have hle : (adjoinTuple (adjoinTuple K ![Y.u]) Z.b ⊔ IntermediateField.adjoin k (Set.range a)) ≤
      adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
    · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hs := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le hle hF.2.2.2.1
  have h := Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.isGaussTuple_append hF.1 hs
  have e : (Fin.append (1 : Fin N → ℝ≥0) (1 : Fin X.e → ℝ≥0)) = 1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [e] at h
  exact h

end
end ChartExtension
end Desingularization.SemistableReduction.EquivariantActions
