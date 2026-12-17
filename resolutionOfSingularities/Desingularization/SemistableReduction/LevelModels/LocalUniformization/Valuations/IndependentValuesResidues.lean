import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.AbhyankarInequality.AbhyankarInequality
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IndependentValuesResidues

variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0}

theorem algebraicIndependent_sumElim {r s : ℕ} {x : Fin r → L} {W : Fin s → L} (hx : ValuesMulIndependent k v x) (hW : ResiduesAlgebraicIndependent k v W) :
    AlgebraicIndependent k (Sum.elim x W) :=
  Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.AbhyankarInequality.algebraicIndependent_sum_elim_of_isValueIndependent (vC := v.comap (algebraMap k L)) (v := v) (fun _ => rfl) hx hW

theorem valuesMulIndependent_fin_zero (x : Fin 0 → L) : ValuesMulIndependent k v x := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.AbhyankarInequality.isValueIndependent_fin_zero x

theorem residuesAlgebraicIndependent_fin_zero (W : Fin 0 → L) : ResiduesAlgebraicIndependent k v W :=
  Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.AbhyankarInequality.isResidueAlgIndependent_fin_zero (vC := v.comap (algebraMap k L)) (v := v) (fun _ => rfl) W

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IndependentValuesResidues
