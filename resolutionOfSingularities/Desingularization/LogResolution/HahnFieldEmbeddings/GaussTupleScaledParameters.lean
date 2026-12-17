import Desingularization.LogResolution.HahnFieldEmbeddings.PullbackIdentityPrinciple
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HahnSeriesTranslationFamily
import Desingularization.LogResolution.StableChartRefinement.GaussBaseField
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.GaussTuple
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.AdditiveWords.IdentityPrinciple
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isGaussTuple_left_of_isGaussTuple_append (Z : GaussExtension Y) (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1 := by
  have h := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective hG (Fin.castAdd_injective N X.e)
  have e1 : (Fin.append a Y.c ∘ Fin.castAdd X.e) = a := by
    funext i
    simp
  have e2 : ((1 : Fin (N + X.e) → ℝ≥0) ∘ Fin.castAdd X.e) = 1 := by
    funext i
    simp
  rw [e1, e2] at h
  exact h

theorem isGaussTuple_append_scaledParams (Z : GaussExtension Y) (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.s') 1 := by
  have ha := isGaussTuple_left_of_isGaussTuple_append Z hG
  have hK : IsGaussTuple (normValuation Ω) K.val a 1 :=
    Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono ((le_sup_left : K ≤ adjoinTuple K ![Y.u]).trans le_sup_left) ha
  have hF := gaussTuplesOfAdjunctions (X := X) (Y := Y) Z hK
  have hle : (adjoinTuple (adjoinTuple K ![Y.u]) Z.b ⊔ IntermediateField.adjoin k (Set.range a)) ≤
      adjoinTuple (adjoinTuple (adjoinTuple K a) ![Y.u]) Z.b := by
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact le_sup_left.trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans le_sup_left
    · exact le_sup_right
    · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hs := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_mono hle hF.2.2.2.1
  have h := Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies.isGaussTuple_append hF.1 hs
  have e : (Fin.append (1 : Fin N → ℝ≥0) (1 : Fin X.e → ℝ≥0)) = 1 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [e] at h
  exact h

end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords
