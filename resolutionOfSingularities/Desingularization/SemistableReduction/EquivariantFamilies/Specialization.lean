import Desingularization.SemistableReduction.EquivariantFamilies.GaussVariablesAdjoin
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.EquivariantActions.SecondExtensionExpansion Desingularization.SemistableReduction.FormalFlows.PushedEmbedding

theorem existsSpecialization {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
    {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X} :
    ExistsSpecialization (X := X) (Y := Y) := by
  intro Z j hj hB hC hAC hk c
  haveI := hC
  haveI := hAC
  haveI := hk
  have hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := hB.triv
  have hwN : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    ext
    simpa using hB.triv c hc
  have hL := henselianValuesMemHenselization_of_isAlgClosed hwN
  obtain ⟨ϑ, h1, h2⟩ := exists_algHom_adjoinTuple_gaussVariables_eq hL hw Z hj c
  refine ⟨ϑ, fun π₂ hπ₂ b f hf => ?_, h2⟩
  have hπ : π₂ = restrictPoint K.val (chartSubring X.C₂) := RingHom.ext fun x => hπ₂ x
  subst hπ
  rw [h1 b f hf]
  rfl

end Desingularization.SemistableReduction.EquivariantActions
