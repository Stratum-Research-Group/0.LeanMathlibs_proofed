import Desingularization.LogResolution.HahnFieldEmbeddings.SecondPointMapExtension
open IntermediateField
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution Desingularization.LogResolution.PushedBall.PushedPoint

theorem specialisationExists {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
    {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X} :
    SpecialisationExists (X := X) (Y := Y) := by
  intro Z j hj hB hC hAC hk c
  haveI := hC
  haveI := hAC
  haveI := hk
  have hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := hB.triv
  have hwN : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    ext
    simpa using hB.triv c hc
  have hL := henselianFunctionValuesMemHenselization hwN
  obtain ⟨ϑ, h1, h2⟩ := exists_algHom_adjoinTuple_eq_secondPointMap_and_variables hL hw Z hj c
  refine ⟨ϑ, fun π₂ hπ₂ b f hf => ?_, h2⟩
  have hπ : π₂ = restrictPoint K.val (centerSubring X.C₂) := RingHom.ext fun x => hπ₂ x
  subst hπ
  rw [h1 b f hf]
  rfl

end Desingularization.LogResolution.AdditiveWords
