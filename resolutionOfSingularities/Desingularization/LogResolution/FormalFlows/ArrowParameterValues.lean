import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.TopologicalClosureAdjoin
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.RationalRankChart
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
open IntermediateField MvPolynomial Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.AdditiveWords.IdentityPrinciple Desingularization.LogResolution.AdditiveWords.EvaluationAlongAlgHom
namespace FieldRangeComposition
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

open Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.PushedChart in
theorem mem_topologicalClosure_of_isSpecialisationAt [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hth : IsSpecialisationAt Z j c ϑ) :
    ∀ f, ϑ f ∈ topologicalClosure (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := by
  refine ThetaClosure.apply_mem_of_mem_firstChart_of_mem_variables Z ϑ _ (fun f hf => ?_) (fun i f hf => ?_)
  · rw [hth.1 (restrictPoint K.val (centerSubring X.C₂)) (fun _ => rfl) ⟨⟨f, X.C₁.mem_of_mem_centerRing hf⟩, hf⟩ f rfl]
    refine ThetaClosure.apply_mem_closure_of_isHenselianLetterExtension (X.h₂ true) _ (PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₂) _ (fun r => ⟨(X.C₂.valuation_le_one r.2 : ‖((r : K) : Ω)‖₊ ≤ 1),
      fun h => (h : ‖((r : K) : Ω)‖₊ < 1)⟩) _ fun i => PointEvaluation.norm_mul_paramDivOfElements_le_one (PointEvaluation.norm_constantsAtRatio_le_one hB Z hj c) i X.ν_le.1) _ (fun x => ?_) _
    exact MvPolynomial.eval₂_mem (s := (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubfield.toSubring.toSubsemiring) (fun d _ => (PointEvaluation.toAdjoinParamAndTuple Z _).2)
      fun i => mul_mem (PointEvaluation.toAdjoinParamAndTuple Z _).2 (ThetaClosure.paramDivOfElements_constantsAtRatio_mem Z j c _ (ThetaClosure.variables_mem_adjoinTuple Z) i)
  · rw [hth.2 i f hf]
    exact subset_closure (ThetaClosure.variables_mem_adjoinTuple Z i)

theorem isGaussTuple_arrowParameterValues [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (hth : IsSpecialisationAt Z j c ϑ)
    (hG : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) ϑ.fieldRange.val (arrowParameterValues Y (constantsAtRatio Z j c)) 1 := by
  refine Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_of_dense (Desingularization.LogResolution.AdditiveWords.EvaluationAlongAlgHom.isGaussTuple_arrowParameterValues hB Z hj c hG) fun z hz ε hε => ?_
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  have h := mem_topologicalClosure_of_isSpecialisationAt hB Z hj c ϑ hth f
  rw [mem_topologicalClosure_iff] at h
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 h ε hε
  exact ⟨y, hy, by rw [← dist_eq_norm]; exact hd⟩

end
end FieldRangeComposition
end Desingularization.LogResolution.AdditiveWords
