import Desingularization.SemistableReduction.EquivariantFamilies.ScaledSecondExtensionInjective
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.PushedEmbedding Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem adjoinTuple_gaussVariables_le_adjoinTuple_variables (Z : LaterGaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b ≤ adjoinTuple K (parameterAndGaussVariables Z) := by
  refine sup_le (sup_le le_sup_left ?_) ?_
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact mem_adjoinTuple K (parameterAndGaussVariables Z) 0
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_adjoinTuple K (parameterAndGaussVariables Z) i.succ

theorem exists_algHom_adjoinTuple_gaussVariables_eq [CompleteSpace Ω] (hL : HenselianValuesMemHenselization k Ω) (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) :
    ∃ ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω,
      (∀ (b : chartSubring X.C₁) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f = scaledSecondExtension Y (polynomialConstants Z j c) b) ∧
      ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = parameterAndGaussVariables Z i → ϑ f = parameterAndGaussVariables Z i := by
  obtain ⟨θ₁, hθ⟩ := exists_algHom_eq_scaledSecondExtension hL hw Z hj c
  obtain ⟨Q, h1, h2⟩ := exists_algHom_adjoinTuple_extend θ₁ (eval₂Hom_injective_of_isGaussTuple (Desingularization.SemistableReduction.FormalFlows.TowerExtensions.isGaussTuple_variables Z) (cons_parameterNorm_gaussRadii_pos Z)) (eval₂Hom_variables_injective hL hw Z hj c θ₁ hθ)
  refine ⟨Q.comp (IntermediateField.inclusion (adjoinTuple_gaussVariables_le_adjoinTuple_variables Z)), fun b f hf => ?_, fun i f hf => ?_⟩
  · have e : IntermediateField.inclusion (adjoinTuple_gaussVariables_le_adjoinTuple_variables Z) f =
        IntermediateField.inclusion (le_sup_left : K ≤ adjoinTuple K (parameterAndGaussVariables Z)) (b : K) := by
      apply Subtype.ext
      rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, e, h1, hθ]
  · have e : IntermediateField.inclusion (adjoinTuple_gaussVariables_le_adjoinTuple_variables Z) f = ⟨parameterAndGaussVariables Z i, mem_adjoinTuple K (parameterAndGaussVariables Z) i⟩ := by
      apply Subtype.ext
      rw [IntermediateField.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, e, h2]

end Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion
