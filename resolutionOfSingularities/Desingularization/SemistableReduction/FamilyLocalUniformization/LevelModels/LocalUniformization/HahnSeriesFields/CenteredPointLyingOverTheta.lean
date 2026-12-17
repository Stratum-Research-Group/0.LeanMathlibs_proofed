import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HenselianFunctionsAndShiftedPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableToricRefinementOfProductChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.LetterVarNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SameUnitBallEquivalence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AlgHomEqualizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartRingInclusions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtensionToCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SpecializedParamRadius
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem nnnorm_specializedParam_identityPoint_le_radius (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (i : Fin X.e) : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) i‖₊ ≤ X.ρ := by
  have e : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) i = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u := congrFun (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.specializedParam_identityPoint Z j c) i
  have h2 : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u‖ ≤ X.ρ := by
    rw [norm_div, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_distinguishedVar]
    have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
    have hρ : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
    have hc : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i‖ ≤ 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.norm_evalConstantsAtRatio_le_one Z hj c hc1 i
    rw [div_le_iff₀ hr]
    nlinarith
  rw [e]
  exact_mod_cast h2

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SpecializedParamRadius

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem exists_isCentredPoint_liesOver_theta (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (D : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ThetaDynamics (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))
    (hC : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.DynamicsHypotheses Z D H₀) (c : Fin X.e → Polynomial k) (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hϑS : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ S)
    (hid : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IsPointOver Z ϑ S S.val (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)))
    (P₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (hP₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IsPointOver Z ϑ S S.val P₀) (hR2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.IsRestrictionOfPoint X P₀.1)
    (hP₀a : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) :
    ∃ π₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π₁ ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π₁ (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c) P₀) := by
  obtain ⟨hLev, hΘ, -, -, hE0, hE1, hGen, hb1, hsmall, -, hB, -⟩ := hC
  have hE : D.E0 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) := hE0 ▸ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.isConjugateOfIdentity_identityPoint Z
  have hG : D.Gen (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y) := hGen ▸ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.isGenericParameter_identityPoint Z
  have h6 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z ∈ D.Lev 6 := D.E0_lev _ hE
  have h3 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z ∈ D.Lev 3 := D.lev_anti _ (D.lev_anti _ (D.lev_anti _ h6))
  have h1 : (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z).1 ∈ X.Lev 1 := by
    have h1' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z ∈ D.Lev 1 := D.lev_anti _ (D.lev_anti _ h3)
    rw [hLev] at h1'
    exact h1'.1
  have hlc : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) ∈ D.small := (hsmall _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SpecializedParamRadius.nnnorm_specializedParam_identityPoint_le_radius Z hj c hc1)
  have hs0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y ∈ D.small := D.gen_small _ _ hG
  have hcpr : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c ∈ D.small := D.small.sub_mem hs0 hlc
  have heq : D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) = P₀ := by
    apply Prod.ext
    · apply Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.productChartRing_algHom_ext X.C₁ a
      · intro f hf
        have hfK : (f : Ω) ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hf
        let F : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z hfK⟩
        let z : S := ⟨ϑ F, hϑS F hf⟩
        rw [hid.1 F f z hf rfl rfl, hP₀.1 F f z hf rfl rfl]
      · intro i f hf
        rw [hP₀a i f hf, hΘ]
        show X.mΘ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z).1 f = a i
        rw [(X.map_apply_eq_of_eq_param _ h1 i f hf).1 true _ ((hsmall _).1 hlc)]
        exact hf
    · funext i
      rw [hΘ]
      exact (hP₀.2.2 i ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, hvS i⟩ rfl).symm
  have hcl : D.Close (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c) P₀) (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) := by
    have := D.close_add _ hlc _ hcpr _ h3
    rwa [heq, show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) + Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter]] at this
  have hQ : D.E1 (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) := D.gen_E1 _ _ hE hG
  have hb := D.b1_ball _ _ _ hQ (D.b1_equiv.refl _) (D.close_symm _ _ hcl)
  rw [hb1] at hb
  rcases hb with he | ⟨π, π', hπ, -, ho', hs⟩
  · rw [hE1] at hQ
    rw [← he]
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.exists_isCenteredPoint_liesOver hB Z _ hQ
  · exact ⟨π', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_inSameUnitBall hπ hs, ho'⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
