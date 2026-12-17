import Desingularization.SemistableReduction.StableCharts.FamilyExistenceConditions
import Desingularization.SemistableReduction.StableCharts.GaussTupleSwap
import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleAppend
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

noncomputable abbrev adjoinedField (Z : LaterGaussExtension Y) : IntermediateField k Ω := adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b

theorem isGaussTuple_pushVariables_adjoin_parameter (Y : PushedValuation X) : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) ![Y.u]).val Y.s' 1 :=
  MonomialElements.isGaussTuple_of_append_left (c := Y.c) (Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_sup_adjoin_of_append Y.gauss)

theorem adjoinTuple_pushVariables_le (Y : PushedValuation X) : adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Y.s' ≤
    adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
  refine le_sup_left.trans' (sup_le (sup_le le_sup_left ?_) ?_)
  · refine (adjoin_le_iff).2 ?_
    rintro _ ⟨i, rfl⟩
    have h := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.mem_sup_adjoin_range_self (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))
      (Fin.castAdd _ i)
    simpa using h
  · refine (adjoin_le_iff).2 ?_
    rintro _ ⟨i, rfl⟩
    have h := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.mem_sup_adjoin_range_self (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))
      (Fin.natAdd 1 (Fin.castAdd X.e i))
    simpa using h

theorem isGaussTuple_pushVariables_adjoinedField (Z : LaterGaussExtension Y) : IsGaussTuple (normValuation Ω) (adjoinedField Z).val Y.s' 1 :=
  MonomialElements.isGaussTuple_adjoinTuple_swap (isGaussTuple_pushVariables_adjoin_parameter Y) (MonomialElements.isGaussTuple_of_le (adjoinTuple_pushVariables_le Y) Z.gauss)

end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
