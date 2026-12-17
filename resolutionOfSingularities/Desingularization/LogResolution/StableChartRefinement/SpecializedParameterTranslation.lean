import Desingularization.LogResolution.StableChartRefinement.DynamicsHypotheses
import Desingularization.LogResolution.StableChartRefinement.ScaledParameterNorms
import Desingularization.LogResolution.StableChartRefinement.StableToricRefinementOfProductChart
import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

namespace SpecializedTranslation

theorem specializedParameter_mem_small_and_translate_snd_eq {Z : GaussExtension Y} {D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)}
    (hc : DynamicsHypotheses Z D H₀) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) :
    (∀ Q : Point Z, ‖Q.2 0‖ = ‖Y.u‖ → ‖Q.2 j.succ‖ = ‖Z.b j‖ → specializedParameter Z j c Q ∈ D.small) ∧
    (∀ Q : Point Z, ‖Q.2 0 - Y.u‖ < ‖Y.u‖ → ‖Q.2 j.succ - Z.b j‖ < ‖Z.b j‖ →
      specializedParameter Z j c Q - specializedParameter Z j c (identityPoint Z) ∈ D.tiny) ∧
    (∀ s (Q : Point Z), (D.Θ s Q).2 = Q.2) ∧ (∀ s (Q : Point Z), (D.Θi s Q).2 = Q.2) ∧
    (∀ (l : ℕ) (Q : Point Z), Q ∈ D.Lev l → ‖Q.2 0‖ = ‖Y.u‖) ∧
    D.Gen (identityPoint Z) (baseParameter Y) ∧ D.E0 (identityPoint Z) ∧ baseParameter Y ∈ D.small := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsm, hti, hB, hC, hA, hk, hIF, hH₀⟩ := hc
  have hk' : ∀ x : k, x ≠ 0 → ‖algebraMap k Ω x‖ = 1 := fun x hx => hB.triv x hx
  have hu : (0 : ℝ) < ‖Y.u‖ := norm_pos_iff.mpr (gaussVariable_ne_zero Y)
  refine ⟨fun Q hQ hb => (hsm _).2 fun i => ?_,
    fun Q hQ hb => (hti _).2 fun i => ?_,
    fun s Q => by rw [h2]; rfl, fun s Q => by rw [h3]; rfl,
    fun l Q hQ => by rw [h1] at hQ; exact hQ.2 0, by rw [h7]; exact StableToricRefinement.isGenericAtIdentity Z,
    by rw [h5]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩,
    (hsm _).2 fun i => ?_⟩
  · have h := Specialization.norm_specializedParameter_le hk' Z hj c Q hQ hb i
    refine nnnorm_div_le_radius Y _ (Q.2 0) ?_ hQ
    have e : specializedParameter Z j c Q i = Polynomial.aeval (Q.2 j.succ / Q.2 0) (c i) / Q.2 0 := rfl
    rw [e, norm_div, hQ, div_le_div_iff_of_pos_right hu] at h
    exact h
  · have hb0 : (0 : ℝ) < ‖Z.b j‖ := lt_of_le_of_lt (norm_nonneg _) hb
    have h := Specialization.nnnorm_specializedParameter_sub_mul_lt_one hk' Z hj c (identityPoint Z) Q (by simpa [identityPoint, allGaussVars] using hu)
      (by simpa [identityPoint, allGaussVars] using hb0) hQ hb i
    simpa only [Pi.sub_apply] using h
  have : (baseParameter Y) i = Y.s' i / Y.u := rfl
  rw [this]; exact nnnorm_div_le_radius Y _ _ (by rw [← coe_nnnorm, nnnorm_scaledParams Y i]; simp) rfl

theorem specializedParameter_translateInv {Z : GaussExtension Y} {D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)}
    (hc : DynamicsHypotheses Z D H₀) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (s : Fin X.e → Ω) (Q : Point Z) :
    specializedParameter Z j c (D.Θi s Q) = specializedParameter Z j c Q := by
  unfold specializedParameter; rw [(specializedParameter_mem_small_and_translate_snd_eq hc hj c).2.2.2.1]

end SpecializedTranslation

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
