import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GaussVariableAdjoin
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SurfaceSubstitution Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding

theorem existsSpecialization {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
    {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X} :
    ExistsSpecialization (X := X) (Y := Y) := by
  intro Z j hj hB hC hAC hk c hc1 hc2
  haveI := hC
  haveI := hAC
  haveI := hk
  have hL := henselianFunctionValuesMemHenselization_of_isGround (k := k) (Ω := Ω) hB.ground
  obtain ⟨ϑ, h1, h2⟩ := exists_algHom_adjoinParams_gaussVar_eq hL Z hj c hc1
  refine ⟨ϑ, hc1, hc2, fun π₂ hπ₂ b f hf => ?_, h2⟩
  have hπ : π₂ = restrictPoint K.val (chartSubring X.C₂) := RingHom.ext fun x => hπ₂ x
  subst hπ
  rw [h1 b f hf]
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
