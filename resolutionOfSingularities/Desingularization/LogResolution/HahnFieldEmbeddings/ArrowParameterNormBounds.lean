import Desingularization.LogResolution.HahnFieldEmbeddings.PulledPointFunctionInverse
import Desingularization.LogResolution.StableChartRefinement.ConjugateOfIdentity
import Desingularization.LogResolution.StableChartRefinement.RestrictedPointAdmissibility
import Desingularization.LogResolution.StableChartRefinement.ConstantParameterPoint
import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ArrowParameterNorms
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_isPresentedFunction_symm_extendedPoint [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) {g : Ω ≃ₐ[k] Ω} (hg : IsCompatibleAutomorphism Z g)
    {A : Subalgebra k Ω} (hA : ContainsChartGenerators Y A) :
    ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ∃ F, PushedBall.IsPresentedFunction (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g.symm (Z.Qb f) := by
  intro f hC
  let b : centerSubring X.C₁ := ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₁ hC⟩, hC⟩
  refine ⟨pulledPointFunction hA b, ⟨_, pulledPointFunction_isPresentedFunctionWithResidue Z hA b⟩, ?_⟩
  rw [pulledPointFunction_apply_val_eq_symm Z g hg hA b]

theorem norm_arrowParameterValues_le_one_of_le_one (cv : Fin X.e → Ω) (hc : ∀ i, ‖cv i‖ ≤ 1) : ∀ i, ‖arrowParameterValues Y cv i‖ ≤ 1 := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [arrowParameterValues, Fin.append_left]
    rw [norm_tuple_apply_eq_one Y i]
  · simp only [arrowParameterValues, Fin.append_right]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_scaledParams_eq_one Y i]
    · rw [norm_neg]; exact hc i

theorem norm_arrowParameterValues_constantsAtRatio_le_one (hB : IsLargeHahnField k Ω) (_hG : IsGaussTuple (normValuation Ω) K.val a 1) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru)
    (c : Fin X.e → Polynomial k) : ∀ i, ‖arrowParameterValues Y (constantsAtRatio Z j c) i‖ ≤ 1 :=
  norm_arrowParameterValues_le_one_of_le_one _ fun i => norm_constantsAtRatio_le_one hB.triv Z hj c i

end
end Desingularization.LogResolution.AdditiveWords.ArrowParameterNorms
