import Desingularization.LogResolution.StableChartRefinement.SmallnessOfFieldRange
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem isGaussTuple_append_familyParams [CompleteSpace Ω] (Y : PushedValuation X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (d : Fin X.e → Ω)
    (hd : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val d 1) :
    IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append Y.c d) 1 := by
  have h1 := isGaussTuple_comp_of_injective (isGaussTuple_append_familyParams_fieldRange presentedFunctionTateExpansion Y hga) (Fin.natAdd_injective X.e N)
  have hc : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val Y.c 1 := by
    convert h1 using 1 <;> funext i <;> simp
  have hle : Y.Q.fieldRange ⊔ adjoin k (range Y.c) ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine sup_le le_sup_right (le_trans ?_ le_sup_left)
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have := PushedPoint.mem_adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.natAdd 1 (Fin.natAdd X.e i))
    rwa [Fin.append_right, Fin.append_right] at this
  have h2 := isGaussTuple_append hc (isGaussTuple_mono hle hd)
  have e : Fin.append (1 : Fin X.e → ℝ≥0) (1 : Fin X.e → ℝ≥0) = 1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  rwa [e] at h2

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
