import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.GroundValuationRing.GroundValuationRing
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationPrimitiveElement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_coeff_mul_le_one {P Q : Polynomial Ω} (hP : ∀ i, w (P.coeff i) ≤ 1) (hQ : ∀ i, w (Q.coeff i) ≤ 1)
    (i : ℕ) : w ((P * Q).coeff i) ≤ 1 := by
  rw [coeff_mul]
  apply Valuation.map_sum_le
  intro x _
  rw [map_mul]
  exact mul_le_one' (hP _) (hQ _)

theorem valuation_coeff_prod_X_sub_C_le_one (s : Multiset Ω) (hs : ∀ r ∈ s, w r ≤ 1) (i : ℕ) :
    w ((s.map (fun a => X - C a)).prod.coeff i) ≤ 1 := by
  induction s using Multiset.induction_on generalizing i with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine valuation_coeff_mul_le_one (fun j => ?_) (ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr))) i
    rw [coeff_sub, coeff_X, coeff_C]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs
      · exact hs a (by simp)
      · simp

theorem valuation_le_one_of_mem_adjoin (_hw : IsAdmissibleBase k Ω w) {S : Set Ω} (h : ∀ x ∈ S, w x ≤ 1) :
    ∀ f ∈ Algebra.adjoin (groundValuationRing k w) S, w f ≤ 1 :=
  Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.GroundValuationRing.valuation_le_one_of_mem_adjoin_groundValuationRing h

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationPrimitiveElement
