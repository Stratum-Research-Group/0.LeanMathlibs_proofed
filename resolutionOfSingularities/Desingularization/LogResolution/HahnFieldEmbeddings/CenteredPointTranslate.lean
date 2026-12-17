import Desingularization.LogResolution.HahnFieldEmbeddings.LocalSubalgebraPrinciples
import Desingularization.LogResolution.StableChartRefinement.StableToricRefinementOfProductChart
import Desingularization.LogResolution.StableChartRefinement.RestrictedPointAdmissibility
import Desingularization.LogResolution.StableChartRefinement.SameChartBall
import Desingularization.LogResolution.StableChartRefinement.AutomorphismEqualizerSubalgebra
import Desingularization.LogResolution.StableChartRefinement.ChartInclusions
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraExtension
import Desingularization.LogResolution.AdjoinedVariables.GaussVariablesRatios
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.AdditiveWords.SpecializedParameterRadius
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem nnnorm_specializedParameter_le_radius (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (i : Fin X.e) : ‖specializedParameter Z j c (identityPoint Z) i‖₊ ≤ X.ρ := by
  have e : specializedParameter Z j c (identityPoint Z) i = constantsAtRatio Z j c i / Y.u := congrFun (specializedParameter_identityPoint Z j c) i
  have h2 : ‖constantsAtRatio Z j c i / Y.u‖ ≤ X.ρ := by
    rw [norm_div, GaussStableDynamics.norm_gaussVariable]
    have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
    have hρ : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
    have hc : ‖constantsAtRatio Z j c i‖ ≤ 1 := norm_constantsAtRatio_le_one hB.triv Z hj c i
    rw [div_le_iff₀ hr]; nlinarith
  rw [e]; exact_mod_cast h2

end
end Desingularization.LogResolution.AdditiveWords.SpecializedParameterRadius

namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_isCentredPoint_liesOver_translate (Z : GaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hC : DynamicsHypotheses Z D H₀) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, allGaussVars Z i ∈ S)
    (hid : IsLiftedPoint Z ϑ S S.val (D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z)))
    (P₀ : Point Z) (hP₀ : IsLiftedPoint Z ϑ S S.val P₀) (hR2 : SecondChartExtension.IsRestrictionSecondChart X P₀.1)
    (hP₀a : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) :
    ∃ π₁ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁ ∧ LiesOver Z π₁ (D.Θ (shiftedParameter Z j c) P₀) := by
  obtain ⟨hLev, hΘ, -, -, hE0, hE1, hGen, hb1, hsmall, -, hB, -⟩ := hC
  have hE : D.E0 (identityPoint Z) := hE0 ▸ UnitBallMoves.isConjugateOfIdentity_identityPoint Z
  have hG : D.Gen (identityPoint Z) (baseParameter Y) := hGen ▸ StableToricRefinement.isGenericAtIdentity Z
  have h6 : identityPoint Z ∈ D.Lev 6 := D.E0_lev _ hE
  have h3 : identityPoint Z ∈ D.Lev 3 := D.lev_anti _ (D.lev_anti _ (D.lev_anti _ h6))
  have h1 : (identityPoint Z).1 ∈ X.Lev 1 := by
    have h1' : identityPoint Z ∈ D.Lev 1 := D.lev_anti _ (D.lev_anti _ h3)
    rw [hLev] at h1'; exact h1'.1
  have hlc : specializedParameter Z j c (identityPoint Z) ∈ D.small := (hsmall _).2 (SpecializedParameterRadius.nnnorm_specializedParameter_le_radius hB Z hj c)
  have hs0 : baseParameter Y ∈ D.small := D.gen_small _ _ hG
  have hcpr : shiftedParameter Z j c ∈ D.small := D.small.sub_mem hs0 hlc
  have heq : D.Θ (specializedParameter Z j c (identityPoint Z)) (identityPoint Z) = P₀ := by
    apply Prod.ext
    · apply StableToricRefinement.FamilyEquivariance.centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a
      · intro f hf
        have hfK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_centerRing X.C₁ hf
        let F : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨f, GaussStableDynamics.le_adjoinTuple_gaussVariable_gaussVars Z hfK⟩
        let z : S := ⟨ϑ F, hϑS F hf⟩
        rw [hid.1 F f z hf rfl rfl, hP₀.1 F f z hf rfl rfl]
      · intro i f hf
        rw [hP₀a i f hf, hΘ]
        show X.mΘ true (specializedParameter Z j c (identityPoint Z)) (identityPoint Z).1 f = a i
        rw [(X.moves_apply_eq_of_mem_pointLevel_one _ h1 i f hf).1 true _ ((hsmall _).1 hlc)]
        exact hf
    · funext i
      rw [hΘ]
      exact (hP₀.2.2 i ⟨allGaussVars Z i, hvS i⟩ rfl).symm
  have hcl : D.Close (D.Θ (shiftedParameter Z j c) P₀) (D.Θ (baseParameter Y) (identityPoint Z)) := by
    have := D.close_add _ hlc _ hcpr _ h3
    rwa [heq, show specializedParameter Z j c (identityPoint Z) + shiftedParameter Z j c = baseParameter Y by simp [shiftedParameter]] at this
  have hQ : D.E1 (D.Θ (baseParameter Y) (identityPoint Z)) := D.gen_E1 _ _ hE hG
  have hb := D.b1_ball _ _ _ hQ (D.b1_equiv.refl _) (D.close_symm _ _ hcl)
  rw [hb1] at hb
  rcases hb with he | ⟨π, π', hπ, -, ho', hs⟩
  · rw [hE1] at hQ
    rw [← he]
    exact GaussStableDynamics.exists_isCentredPoint_liesOver_of_isConjugateOverChartPoint hB Z _ hQ
  · exact ⟨π', GaussStableDynamics.isCentredPoint_of_isInUnitBallOf hπ hs, ho'⟩

end Desingularization.LogResolution.AdditiveWords.PulledPointFunction
