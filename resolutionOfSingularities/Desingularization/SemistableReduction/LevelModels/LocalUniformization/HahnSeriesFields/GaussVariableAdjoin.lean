import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ScaledPointInjectivity
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem adjoinParams_gaussVar_le_adjoinParams_variables (Z : LaterGaussExtension Y) : adjoinParams (adjoinParams K ![Y.u]) Z.b ≤ adjoinParams K (allVars Z) := by
  refine sup_le (sup_le le_sup_left ?_) ?_
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact mem_adjoinParams K (allVars Z) 0
  · rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact mem_adjoinParams K (allVars Z) i.succ

theorem exists_algHom_adjoinParams_gaussVar_eq [CompleteSpace Ω] (hL : HenselianFunctionValuesMemHenselization k Ω)
    (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) :
    ∃ ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω,
      (∀ (b : chartSubring X.C₁) (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f = secondExtensionAtScaledPoint Y (evalConstantsAtRatio Z j c) b) ∧
      ∀ i (f : adjoinParams (adjoinParams K ![Y.u]) Z.b), (f : Ω) = allVars Z i → ϑ f = allVars Z i := by
  obtain ⟨θ₁, hθ⟩ := exists_algHom_eq_secondExtensionAtScaledPoint hL Z hj c hc
  obtain ⟨Q, h1, h2⟩ := exists_algHom_adjoinParams_extend θ₁ (eval₂Hom_injective_of_isGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.isGaussTuple_variables Z) (cons_radius_gaussRadius_pos Z))
    (eval₂Hom_variables_injective hL Z hj c hc θ₁ hθ)
  refine ⟨Q.comp (IntermediateField.inclusion (adjoinParams_gaussVar_le_adjoinParams_variables Z)), fun b f hf => ?_, fun i f hf => ?_⟩
  · have e : IntermediateField.inclusion (adjoinParams_gaussVar_le_adjoinParams_variables Z) f =
        IntermediateField.inclusion (le_sup_left : K ≤ adjoinParams K (allVars Z)) (b : K) := by
      apply Subtype.ext
      rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, e, h1, hθ]
  · have e : IntermediateField.inclusion (adjoinParams_gaussVar_le_adjoinParams_variables Z) f = ⟨allVars Z i, mem_adjoinParams K (allVars Z) i⟩ := by
      apply Subtype.ext
      rw [IntermediateField.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, e, h2]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution
