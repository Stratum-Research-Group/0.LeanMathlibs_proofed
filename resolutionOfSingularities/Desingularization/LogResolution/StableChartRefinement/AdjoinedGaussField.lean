import Desingularization.LogResolution.StableChartRefinement.FamilyOfDynamics
import Desingularization.LogResolution.StableChartRefinement.GaussTupleSwap
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

noncomputable abbrev adjoinedField (Z : GaussExtension Y) : IntermediateField k Ω := adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b

theorem isGaussTuple_scaledParams_adjoin_gaussVariable (Y : PushedValuationWithFamilies X) : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) ![Y.u]).val Y.s' 1 :=
  MonomialElements.isGaussTuple_of_append_left (c := Y.c) (Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_of_append Y.gauss)

theorem adjoinTuple_scaledParams_le_sup_fieldRange (Y : PushedValuationWithFamilies X) : adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Y.s' ≤
    adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
  refine le_sup_left.trans' (sup_le (sup_le le_sup_left ?_) ?_)
  · refine (adjoin_le_iff).2 ?_
    rintro _ ⟨i, rfl⟩
    have := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.apply_mem_sup_adjoin_range (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))
      (Fin.castAdd _ i)
    simpa using this
  · refine (adjoin_le_iff).2 ?_
    rintro _ ⟨i, rfl⟩
    have := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.apply_mem_sup_adjoin_range (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))
      (Fin.natAdd 1 (Fin.castAdd X.e i))
    simpa using this

theorem isGaussTuple_scaledParams_adjoinedField (Z : GaussExtension Y) : IsGaussTuple (normValuation Ω) (adjoinedField Z).val Y.s' 1 :=
  MonomialElements.isGaussTuple_adjoinTuple_swap (isGaussTuple_scaledParams_adjoin_gaussVariable Y) (MonomialElements.isGaussTuple_of_le (adjoinTuple_scaledParams_le_sup_fieldRange Y) Z.gauss)

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
