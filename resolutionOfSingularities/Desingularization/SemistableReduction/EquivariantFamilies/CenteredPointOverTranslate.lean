import Desingularization.SemistableReduction.EquivariantFamilies.HenselianRepresentationProperties
import Desingularization.SemistableReduction.StableCharts.StableToricRefinementOfStabilityCriteria
import Desingularization.SemistableReduction.StableCharts.PushedVariableNormBounds
import Desingularization.SemistableReduction.StableCharts.SameUnitBall
import Desingularization.SemistableReduction.StableCharts.AlgHomEqualizer
import Desingularization.SemistableReduction.StableCharts.ChartSubringInclusions
import Desingularization.SemistableReduction.StableCharts.GaussTupleEvaluation
import Desingularization.SemistableReduction.GoodOpenLoci.SpecializedParameter
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.EquivariantActions.SpecializedParameterRadius
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem nnnorm_specializedParam_identityPoint_le_radius (hB : LargeField k Ω) (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (i : Fin X.e) : ‖specializedParam Z j c (identityPoint Z) i‖₊ ≤ X.ρ := by
  have e : specializedParam Z j c (identityPoint Z) i = polynomialConstants Z j c i / Y.u := congrFun (specializedParam_identityPoint Z j c) i
  have h2 : ‖polynomialConstants Z j c i / Y.u‖ ≤ X.ρ := by
    rw [norm_div, GenericShiftDynamics.norm_parameter]
    have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
    have hρ : (1 : ℝ) < X.ρ * Y.ru := by exact_mod_cast Y.ru_gt
    have hc : ‖polynomialConstants Z j c i‖ ≤ 1 := norm_polynomialConstants_le_one hB.triv Z hj c i
    rw [div_le_iff₀ hr]; nlinarith
  rw [e]; exact_mod_cast h2

end
end Desingularization.SemistableReduction.EquivariantActions.SpecializedParameterRadius

namespace Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem exists_isCentredPoint_liesOver_translate (Z : LaterGaussExtension Y) (j : Fin Z.m) (hj : Z.r j = Y.ru) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hC : StandingHypotheses Z D H₀) (c : Fin X.e → Polynomial k) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hϑS : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, parameterAndGaussVariables Z i ∈ S)
    (hid : IsPointOverComp Z ϑ S S.val (D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z)))
    (P₀ : Point Z) (hP₀ : IsPointOverComp Z ϑ S S.val P₀) (hR2 : BallPointLevels.IsRestrictionOfPoint X P₀.1)
    (hP₀a : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i) :
    ∃ π₁ : productChartRing Z.R₁ a →ₐ[k] Ω, IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁ ∧ LiesOver Z π₁ (D.Θ (shiftedParam Z j c) P₀) := by
  obtain ⟨hLev, hΘ, -, -, hE0, hE1, hGen, hb1, hsmall, -, hB, -⟩ := hC
  have hE : D.E0 (identityPoint Z) := hE0 ▸ UnitBallLifting.isConjugateOfIdentity_identityPoint Z
  have hG : D.Gen (identityPoint Z) (baseParam Y) := hGen ▸ StableToricRefinement.baseParamGenericAtId Z
  have h6 : identityPoint Z ∈ D.Lev 6 := D.E0_lev _ hE
  have h3 : identityPoint Z ∈ D.Lev 3 := D.lev_anti _ (D.lev_anti _ (D.lev_anti _ h6))
  have h1 : (identityPoint Z).1 ∈ X.Lev 1 := by
    have h1' : identityPoint Z ∈ D.Lev 1 := D.lev_anti _ (D.lev_anti _ h3)
    rw [hLev] at h1'; exact h1'.1
  have hlc : specializedParam Z j c (identityPoint Z) ∈ D.small := (hsmall _).2 (SpecializedParameterRadius.nnnorm_specializedParam_identityPoint_le_radius hB Z hj c)
  have hs0 : baseParam Y ∈ D.small := D.gen_small _ _ hG
  have hcpr : shiftedParam Z j c ∈ D.small := D.small.sub_mem hs0 hlc
  have heq : D.Θ (specializedParam Z j c (identityPoint Z)) (identityPoint Z) = P₀ := by
    apply Prod.ext
    · apply StableToricRefinement.ConjugationFamilies.productChartRing_algHom_ext X.C₁ a
      · intro f hf
        have hfK : (f : Ω) ∈ K := MonomialElements.mem_of_mem_localRing X.C₁ hf
        let F : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨f, GenericShiftDynamics.le_adjoinTuple_gaussVariables Z hfK⟩
        let z : S := ⟨ϑ F, hϑS F hf⟩
        rw [hid.1 F f z hf rfl rfl, hP₀.1 F f z hf rfl rfl]
      · intro i f hf
        rw [hP₀a i f hf, hΘ]
        show X.mΘ true (specializedParam Z j c (identityPoint Z)) (identityPoint Z).1 f = a i
        rw [(X.moves_apply_coordinate_eq _ h1 i f hf).1 true _ ((hsmall _).1 hlc)]
        exact hf
    · funext i
      rw [hΘ]
      exact (hP₀.2.2 i ⟨parameterAndGaussVariables Z i, hvS i⟩ rfl).symm
  have hcl : D.Close (D.Θ (shiftedParam Z j c) P₀) (D.Θ (baseParam Y) (identityPoint Z)) := by
    have := D.close_add _ hlc _ hcpr _ h3
    rwa [heq, show specializedParam Z j c (identityPoint Z) + shiftedParam Z j c = baseParam Y by simp [shiftedParam]] at this
  have hQ : D.E1 (D.Θ (baseParam Y) (identityPoint Z)) := D.gen_E1 _ _ hE hG
  have hb := D.b1_ball _ _ _ hQ (D.b1_equiv.refl _) (D.close_symm _ _ hcl)
  rw [hb1] at hb
  rcases hb with he | ⟨π, π', hπ, -, ho', hs⟩
  · rw [hE1] at hQ
    rw [← he]
    exact GenericShiftDynamics.exists_isCentredPoint_liesOver_of_isConjugateOfIdentity hB Z _ hQ
  · exact ⟨π', GenericShiftDynamics.isCentredPoint_of_inUnitBallOf hπ hs, ho'⟩

end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
