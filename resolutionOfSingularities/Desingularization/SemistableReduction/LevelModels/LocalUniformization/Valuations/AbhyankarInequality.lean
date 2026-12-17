import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.IndependentValuesResidues
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IndependentValuesResidues

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem restrictValuation_apply (K : IntermediateField k Ω) (a : K) : restrictValuation w K a = w (a : Ω) := rfl

theorem exists_trdeg_eq_nat (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ n : ℕ, Algebra.trdeg k K = n :=
  Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)

theorem add_le_of_trdeg_eq {K : IntermediateField k Ω} {n : ℕ} (hn : Algebra.trdeg k K = n) {m m' : ℕ}
    {x : Fin m → K} {W : Fin m' → K} (hx : ValuesMulIndependent k (restrictValuation w K) x) (hW : ResiduesAlgebraicIndependent k (restrictValuation w K) W) :
    m + m' ≤ n := by
  have h := (algebraicIndependent_sumElim hx hW).lift_cardinalMk_le_trdeg
  rw [hn] at h
  simp at h
  exact_mod_cast h

theorem bddAbove_valuesMulIndependent_residuesAlgebraicIndependent (hw : IsAdmissibleBase k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    BddAbove {m | ∃ x : Fin m → K, ValuesMulIndependent k (restrictValuation w K) x} ∧
    BddAbove {m | ∃ W : Fin m → K, ResiduesAlgebraicIndependent k (restrictValuation w K) W} := by
  obtain ⟨n, hn⟩ := exists_trdeg_eq_nat K
  refine ⟨⟨n, fun m ⟨x, hx⟩ => ?_⟩, ⟨n, fun m ⟨W, hW⟩ => ?_⟩⟩
  · have := add_le_of_trdeg_eq hn hx (residuesAlgebraicIndependent_fin_zero (fun i => i.elim0)); omega
  · have := add_le_of_trdeg_eq hn (valuesMulIndependent_fin_zero (fun i => i.elim0)) hW; omega

theorem exists_valuesMulIndependent_restrictValuation (hw : IsAdmissibleBase k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ x : Fin (rationalRank k (restrictValuation w K)) → K, ValuesMulIndependent k (restrictValuation w K) x := by
  have hne : ({m | ∃ x : Fin m → K, ValuesMulIndependent k (restrictValuation w K) x} : Set ℕ).Nonempty :=
    ⟨0, fun i => i.elim0, valuesMulIndependent_fin_zero _⟩
  exact Nat.sSup_mem hne (bddAbove_valuesMulIndependent_residuesAlgebraicIndependent hw K).1

theorem exists_residuesAlgebraicIndependent_restrictValuation (hw : IsAdmissibleBase k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K] :
    ∃ W : Fin (residueTrdeg k (restrictValuation w K)) → K, ResiduesAlgebraicIndependent k (restrictValuation w K) W := by
  have hne : ({m | ∃ W : Fin m → K, ResiduesAlgebraicIndependent k (restrictValuation w K) W} : Set ℕ).Nonempty :=
    ⟨0, fun i => i.elim0, residuesAlgebraicIndependent_fin_zero _⟩
  exact Nat.sSup_mem hne (bddAbove_valuesMulIndependent_residuesAlgebraicIndependent hw K).2

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IndependentValuesResidues

namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
open Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IndependentValuesResidues

theorem abhyankarInequality_of_isAdmissibleBase {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hw : IsAdmissibleBase k Ω w) : ValuationChartsAndHenselization.AbhyankarInequality k Ω w := by
  intro K hK _
  obtain ⟨n, hn⟩ := exists_trdeg_eq_nat K
  obtain ⟨x, hx⟩ := exists_valuesMulIndependent_restrictValuation hw K
  obtain ⟨W, hW⟩ := exists_residuesAlgebraicIndependent_restrictValuation hw K
  refine ⟨(bddAbove_valuesMulIndependent_residuesAlgebraicIndependent hw K).1, (bddAbove_valuesMulIndependent_residuesAlgebraicIndependent hw K).2, ?_⟩
  rw [hn]
  exact_mod_cast add_le_of_trdeg_eq hn hx hW

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
