import Desingularization.SemistableReduction.GoodOpenLoci.FiniteIndexEvalValuation
import Desingularization.SemistableReduction.GoodOpenLoci.IntegralCoeffsValuationEval

open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.OneParameterFlows.JetSeparation

variable {k : Type*} [Field k] {Ω : Type*} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem finiteIndex_evalValuationLtOne_of_evalSubValuationLt (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (P₀ Q : Fin 2 → Ω)
    (hP₀ : ∀ i, w (P₀ i) ≤ 1) (hQ : ∀ i, w (Q i) ≤ 1)
    (hfar : 1 ≤ w (Q 0 - P₀ 0) ∨ 1 ≤ w (Q 1 - P₀ 1)) (I : Ideal (MvPolynomial (Fin 2) k))
    (h : ((evalSubValuationLt (k := k) w Q P₀ 1 one_pos).addSubgroupOf (Submodule.toAddSubgroup I)).FiniteIndex) :
    ((evalValuationLtOne (k := k) w P₀).addSubgroupOf (Submodule.toAddSubgroup I)).FiniteIndex := by
  set J := Submodule.toAddSubgroup I with hJ
  set A := (evalSubValuationLt (k := k) w Q P₀ 1 one_pos).addSubgroupOf J with hA
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ w (Q i - P₀ i) := hfar.elim (fun h => ⟨0, h⟩) (fun h => ⟨1, h⟩)
  let φ : J →+ J :=
    { toFun := fun d => ⟨d.1 * X i, I.mul_mem_right _ d.2⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [add_mul] }
  have : (A.comap φ).FiniteIndex := by
    have := AddSubgroup.isFiniteRelIndex_of_finiteIndex (H := A) (K := φ.range)
    exact ⟨by rw [AddSubgroup.index_comap]; exact AddSubgroup.relIndex_ne_zero⟩
  refine AddSubgroup.finiteIndex_of_le (H := A.comap φ ⊓ A) ?_
  intro d hd
  obtain ⟨hd2, hd1⟩ := AddSubgroup.mem_inf.mp hd
  rw [AddSubgroup.mem_comap] at hd2
  rw [hA, AddSubgroup.mem_addSubgroupOf] at hd1 hd2
  rw [AddSubgroup.mem_addSubgroupOf]
  change w (aeval Q (d : MvPolynomial (Fin 2) k) - aeval P₀ (d : MvPolynomial (Fin 2) k)) < 1 at hd1
  change w (aeval Q ((d : MvPolynomial (Fin 2) k) * X i) -
    aeval P₀ ((d : MvPolynomial (Fin 2) k) * X i)) < 1 at hd2
  change w (aeval P₀ (d : MvPolynomial (Fin 2) k)) < 1
  set a := aeval Q (d : MvPolynomial (Fin 2) k)
  set b := aeval P₀ (d : MvPolynomial (Fin 2) k)
  simp only [map_mul, aeval_X] at hd2
  have h3 : w (P₀ i * (a - b)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by simp) (hP₀ i)) hd1
  have e : a * (Q i - P₀ i) = (a * Q i - b * P₀ i) - P₀ i * (a - b) := by ring
  have h4 : w (a * (Q i - P₀ i)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hd2 h3)
  have ha : w a < 1 := by
    by_contra hc
    push Not at hc
    rw [map_mul] at h4
    have : (1 : ℝ≥0) * 1 ≤ w a * w (Q i - P₀ i) := mul_le_mul' hc hi
    rw [one_mul] at this
    exact absurd h4 (not_lt.mpr this)
  have e2 : b = a - (a - b) := by ring
  rw [e2]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hd1)

end Desingularization.SemistableReduction.OneParameterFlows.JetSeparation
