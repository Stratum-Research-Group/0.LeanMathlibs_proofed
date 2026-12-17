import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EquivarianceProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSwap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussTupleAppend
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

noncomputable abbrev adjoinedField (Z : LaterGaussExtension Y) : IntermediateField k Ω := adjoinParams (adjoinParams (adjoinParams K a) ![Y.u]) Z.b

theorem isGaussTuple_letterVar_over_adjoin_distinguishedVar (Y : PushedValuationData X) : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K a) ![Y.u]).val Y.s' 1 :=
  MonomialElements.isGaussTuple_of_append (c := Y.c) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.isGaussTuple_sup_adjoin_of_append Y.gauss)

theorem adjoinParams_letterVar_le_sup_fieldRange (Y : PushedValuationData X) : adjoinParams (adjoinParams (adjoinParams K a) ![Y.u]) Y.s' ≤
    adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
  refine le_sup_left.trans' (sup_le (sup_le le_sup_left ?_) ?_)
  · refine (adjoin_le_iff).2 ?_
    rintro _ ⟨i, rfl⟩
    have := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.castAdd _ i)
    simpa using this
  · refine (adjoin_le_iff).2 ?_
    rintro _ ⟨i, rfl⟩
    have := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.mem_sup_adjoin_range_self (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))
      (Fin.natAdd 1 (Fin.castAdd X.e i))
    simpa using this

theorem isGaussTuple_letterVar_adjoinedField (Z : LaterGaussExtension Y) : IsGaussTuple (normValuation Ω) (adjoinedField Z).val Y.s' 1 :=
  MonomialElements.isGaussTuple_adjoinParams_swap (isGaussTuple_letterVar_over_adjoin_distinguishedVar Y) (MonomialElements.isGaussTuple_of_le (adjoinParams_letterVar_le_sup_fieldRange Y) Z.gauss)

end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
