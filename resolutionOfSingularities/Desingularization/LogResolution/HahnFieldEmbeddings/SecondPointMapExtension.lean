import Desingularization.LogResolution.HahnFieldEmbeddings.SecondPointMapInjective
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal

universe u

namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution

open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem adjoinTuple_gaussVars_le_adjoinTuple_variables (Z : GaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b ≤ adjoinTuple K (allGaussVars Z) := by
  refine sup_le (sup_le le_sup_left ?_) ?_
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact mem_adjoinTuple K (allGaussVars Z) 0
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_adjoinTuple K (allGaussVars Z) i.succ

theorem exists_algHom_adjoinTuple_eq_secondPointMap_and_variables [CompleteSpace Ω] [IsAlgClosed Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) :
    ∃ ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω,
      (∀ (b : centerSubring X.C₁) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f = secondPointMapAtIdentity Y (constantsAtRatio Z j c) b) ∧
      ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = allGaussVars Z i → ϑ f = allGaussVars Z i := by
  obtain ⟨θ₁, hθ⟩ := exists_algHom_eq_secondPointMapAtIdentity hL hw Z hj c
  obtain ⟨Q, h1, h2⟩ :=
    exists_extend_algHom_adjoinTuple_of_injective θ₁ (eval₂Hom_injective_of_isGaussTuple (Desingularization.LogResolution.PushedBall.ChartDynamics.isGaussTuple_variables Z) (cons_gaussRadius_gaussRadii_pos Z)) (eval₂Hom_variables_injective hL hw Z hj c θ₁ hθ)
  refine ⟨Q.comp (IntermediateField.inclusion (adjoinTuple_gaussVars_le_adjoinTuple_variables Z)), fun b f hf => ?_, fun i f hf => ?_⟩
  · have e : IntermediateField.inclusion (adjoinTuple_gaussVars_le_adjoinTuple_variables Z) f =
        IntermediateField.inclusion (le_sup_left : K ≤ adjoinTuple K (allGaussVars Z)) (b : K) := by
      apply Subtype.ext
      rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, e, h1, hθ]
  · have e : IntermediateField.inclusion (adjoinTuple_gaussVars_le_adjoinTuple_variables Z) f = ⟨allGaussVars Z i, mem_adjoinTuple K (allGaussVars Z) i⟩ := by
      apply Subtype.ext
      rw [IntermediateField.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, e, h2]

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
