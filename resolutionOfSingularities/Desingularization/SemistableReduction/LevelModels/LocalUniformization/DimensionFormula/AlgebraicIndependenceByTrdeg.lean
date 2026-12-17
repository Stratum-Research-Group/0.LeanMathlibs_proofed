import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open scoped IntermediateField.algebraAdjoinAdjoin
universe u

open Cardinal in
theorem algebraicIndependent_of_trdeg_le_trdeg_adjoin {k K : Type u} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]
    (x : ι → K) (hK : Algebra.trdeg k K = (Fintype.card ι : Cardinal))
    (hE : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg k (IntermediateField.adjoin k (Set.range x))) :
    AlgebraicIndependent k x := by
  classical
  set E := IntermediateField.adjoin k (Set.range x)
  have hEK : Algebra.trdeg k E ≤ Algebra.trdeg k K :=
    trdeg_le_of_injective (IsScalarTower.toAlgHom k E K) (algebraMap E K).injective
  have hsum := trdeg_add_eq (R := k) (S := E) (A := K)
  have hEeq : Algebra.trdeg k E = (Fintype.card ι : Cardinal) := le_antisymm (hK ▸ hEK) hE
  have h0 : Algebra.trdeg E K = 0 := by
    rw [hEeq, hK] at hsum
    have hlt : Algebra.trdeg E K < ℵ₀ := by
      calc Algebra.trdeg E K ≤ (Fintype.card ι : Cardinal) + Algebra.trdeg E K := le_add_self
        _ = _ := hsum
        _ < ℵ₀ := natCast_lt_aleph0
    obtain ⟨m, hm⟩ := lt_aleph0.1 hlt
    rw [hm] at hsum ⊢
    have : (Fintype.card ι + m : ℕ) = Fintype.card ι := by exact_mod_cast hsum
    have : m = 0 := by omega
    simp [this]
  have : Algebra.IsAlgebraic E K := trdeg_eq_zero_iff.1 h0
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range x)) E K
  have hIsTrBasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x (by
    rw [hK, Cardinal.mk_fintype]; simp)
  exact hIsTrBasis.1

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
