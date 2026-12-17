import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallDynamicsHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DistinguishedVarRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

namespace SpecializedDynamics

theorem dynamicsHypotheses_properties {Z : LaterGaussExtension Y} {D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)} {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)}
    (hc : DynamicsHypotheses Z D H₀) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) :
    (∀ Q : ChartPoint Z, ‖Q.2 0‖ = ‖Y.u‖ → ‖Q.2 j.succ‖ = ‖Z.b j‖ → specializedParam Z j c Q ∈ D.small) ∧
    (∀ Q : ChartPoint Z, ‖Q.2 0 - Y.u‖ < ‖Y.u‖ → ‖Q.2 j.succ - Z.b j‖ < ‖Z.b j‖ →
      specializedParam Z j c Q - specializedParam Z j c (identityPoint Z) ∈ D.tiny) ∧
    (∀ s (Q : ChartPoint Z), (D.Θ s Q).2 = Q.2) ∧ (∀ s (Q : ChartPoint Z), (D.Θi s Q).2 = Q.2) ∧
    (∀ (l : ℕ) (Q : ChartPoint Z), Q ∈ D.Lev l → ‖Q.2 0‖ = ‖Y.u‖) ∧
    D.Gen (identityPoint Z) (baseParam Y) ∧ D.E0 (identityPoint Z) ∧ baseParam Y ∈ D.small := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsm, hti, hB, hC, hA, hk, hIF, hH₀⟩ := hc
  have hu : (0 : ℝ) < ‖Y.u‖ := norm_pos_iff.mpr (distinguishedVar_ne_zero Y)
  refine ⟨fun Q hQ hb => (hsm _).2 fun i => ?_,
    fun Q hQ hb => (hti _).2 fun i => ?_,
    fun s Q => by rw [h2]; rfl, fun s Q => by rw [h3]; rfl,
    fun l Q hQ => by rw [h1] at hQ; exact hQ.2 0, by rw [h7]; exact BallNormStability.isGenericParameter_identityPoint Z,
    by rw [h5]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩,
    (hsm _).2 fun i => ?_⟩
  · have h := Specialization.norm_specializedParam_le Z hj c hc1 Q hQ hb i
    refine nnnorm_div_le_radius Y _ (Q.2 0) ?_ hQ
    have e : specializedParam Z j c Q i = Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) / Q.2 0 := rfl
    rw [e, norm_div, hQ, div_le_div_iff_of_pos_right hu] at h
    exact h
  · have hb0 : (0 : ℝ) < ‖Z.b j‖ := lt_of_le_of_lt (norm_nonneg _) hb
    have h := Specialization.nnnorm_specializedParam_sub_mul_lt_one Z hj c hc1 (identityPoint Z) Q (by simpa [identityPoint, allVars] using hu)
      (by simpa [identityPoint, allVars] using hb0) hQ hb i
    simpa only [Pi.sub_apply] using h
  have : (baseParam Y) i = Y.s' i / Y.u := rfl
  rw [this]; exact nnnorm_div_le_radius Y _ _ (by rw [← coe_nnnorm, nnnorm_letterVar Y i]; simp) rfl

theorem specializedParam_thetaInv {Z : LaterGaussExtension Y} {D : ThetaDynamics (ChartPoint Z) (Fin X.e → Ω)} {H₀ : Finset (adjoinParams (adjoinParams K ![Y.u]) Z.b)}
    (hc : DynamicsHypotheses Z D H₀) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (s : Fin X.e → Ω) (Q : ChartPoint Z) :
    specializedParam Z j c (D.Θi s Q) = specializedParam Z j c Q := by
  have h : (D.Θi s Q).2 = Q.2 := by rw [hc.2.2.1]; rfl
  unfold specializedParam; rw [h]

end SpecializedDynamics

end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
