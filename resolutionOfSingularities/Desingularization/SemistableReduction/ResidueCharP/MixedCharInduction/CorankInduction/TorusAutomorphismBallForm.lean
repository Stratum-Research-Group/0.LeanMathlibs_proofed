import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialBoundsOfGenericIdentityPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementOfGaussHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.AutomorphismBallForms
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementOfGenericBallForms
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.CorankInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallNormStability.MonomialBoundsOfTorusAutomorphisms BallNormStability.monomialBoundsOfTorusAutomorphisms_of_genericAtIdentityPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallNormStability.MonomialBoundsOfTorusAutomorphisms BallNormStability.monomialBoundsOfTorusAutomorphisms_of_genericAtIdentityPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding MonomialBoundsOfTorusAutomorphisms ParametersMemHenselization monomialBoundsOfTorusAutomorphisms_of_genericAtIdentityPoint parametersMemHenselization_of_genericAtIdentityPoint
namespace Bformt
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases hiding BallNormStability.MonomialBoundsOfTorusAutomorphisms BallNormStability.monomialBoundsOfTorusAutomorphisms_of_genericAtIdentityPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding MonomialBoundsOfTorusAutomorphisms ParametersMemHenselization monomialBoundsOfTorusAutomorphisms_of_genericAtIdentityPoint parametersMemHenselization_of_genericAtIdentityPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms
end Bformt
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms in
theorem torusAutomorphismBallForm_of_genericAtIdentityPoint {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
    {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}
    (hG : GenericAtIdentityPoint (X := X) (Y := Y)) : TorusAutomorphismBallForm (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S S₀ hS hS₀ g hg
  obtain ⟨hL, hT, hTi, -, hE0, hE, hGn, hb, hsm, -, hBig, hC, hAC, hAk, hGa, -, -, -, htor, hBI, -, hA₀, hMono, hC2⟩ :=
    id hH
  haveI := hC; haveI := hAC; haveI := hAk
  have hw' : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hBig.ground
  have hP1 : ExistsProductChart k Ω := existsProductChart hw'
  have hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω) := chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw' (ValuationCharts.GroundFields.chartRingsNormal hw')
  have hChartPointsExtend : ChartPointsExtendToHenselization k Ω := chartPointsExtendToHenselization_of_isGround hw'
  have hStabilityProperties : StabilityProperties k Ω := stabilityProperties_of_isGround hw'
  have hV : ∀ i, BallDynamics.allVars Z i ∈ S₀ := fun i => by
    rw [← SetLike.mem_coe, hS₀]; exact varsIn_of_isGenericIdentity hLF hG Z D J R₀ A₀ hH i
  have hmul : ∀ i, ∃ c ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a), ‖c‖ = 1 ∧ g (BallDynamics.allVars Z i) = BallDynamics.allVars Z i * c := by
    intro i
    have hz : BallDynamics.allVars Z i ∈ insert Y.u (Set.range Z.b) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [BallDynamics.allVars]
      · exact Set.mem_insert_of_mem _ ⟨j, by simp [BallDynamics.allVars]⟩
    rcases hg.2.2.2 _ hz with h1 | ⟨l, hl⟩
    · exact ⟨1, one_mem _, norm_one, by rw [h1, mul_one]⟩
    · refine ⟨1 + a l, add_mem (one_mem _) (Algebra.subset_adjoin ⟨l, rfl⟩), ?_, hl⟩
      have := normValuation_one_add_eq_one_of_isGaussTuple hGa l
      exact congrArg NNReal.toReal this
  choose c hcA hcn hcv using hmul
  have hc0 : ∀ i, c i ≠ 0 := fun i h0 => by
    have := hcn i; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hcT : ∀ i, c i ∈ localizedAdjoinRange k a := fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.le_centerSubalgebra _ (hcA i)
  have hciT : ∀ i, (c i)⁻¹ ∈ localizedAdjoinRange k a := fun i =>
    ⟨1, one_mem _, c i, hcA i, NNReal.eq (hcn i), by rw [one_div]⟩
  let w : Fin (Z.m + 1) → productChartRing X.C₁ a := fun i => ⟨c i, localizedAdjoinRange_le_productChartRing a X.C₁ (hcT i)⟩
  let w' : Fin (Z.m + 1) → productChartRing X.C₁ a := fun i => ⟨(c i)⁻¹, localizedAdjoinRange_le_productChartRing a X.C₁ (hciT i)⟩
  obtain ⟨g', hg'i, hg'K, hg'a, hg'v, hg's⟩ := exists_normPreserving_eq_on_variables hBig Z hGa g hg
  obtain ⟨g₁, hg₁T, hg₁v⟩ := exists_isNormPreservingTorusAction_embedding hBig Z hGa g hg
  have hst := htor g₁ hg₁T
  have hT1 : IsTorusElement Z w g₁ := ⟨hg₁T.1, hg₁T.2.1, fun f => hg₁T.2.2.1 _ ⟨f, rfl⟩,
    fun i => by rw [hg₁v]; exact hcv i, hcT, ⟨fun f hf => (hst.1 f hf).1, hst.2⟩⟩
  have hT1' := isTorusElement_symm hStabilityProperties hP1 hLF Z w w' g₁ hT1 hst (fun i => inv_mul_cancel₀ (hc0 i)) hciT
  have hsv : ∀ j : Ω ≃ₐ[k] Ω, (∀ i, j (a i) = a i) → (∀ i, j (BallDynamics.allVars Z i) = BallDynamics.allVars Z i * c i) →
      ∀ i, j.symm (BallDynamics.allVars Z i) = BallDynamics.allVars Z i * (c i)⁻¹ := fun j ha hv i => by
    rw [AlgEquiv.symm_apply_eq, map_mul, hv, apply_eq_self_of_mem_localizedAdjoinRange j ha _ (hciT i), mul_assoc, mul_inv_cancel₀ (hc0 i), mul_one]
  have hg'v' : ∀ i, g' (BallDynamics.allVars Z i) = BallDynamics.allVars Z i * c i := fun i => (hg'v i).trans (hcv i)
  have agree : ∀ j j' : Ω ≃ₐ[k] Ω, (∀ f ∈ K, j f = f) → (∀ f ∈ K, j' f = f) →
      (∀ i, j (BallDynamics.allVars Z i) = j' (BallDynamics.allVars Z i)) → ∀ f ∈ A₀, j f = j' f := by
    intro j j' hj hj' hv f hf
    have : X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range (BallDynamics.allVars Z)) ≤
        AlgHom.equalizer ((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) ((j' : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) := by
      refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
      · show j x = j' x; rw [hj x (mem_intermediateField_of_mem_ring X.C₁ x hx), hj' x (mem_intermediateField_of_mem_ring X.C₁ x hx)]
      · rintro _ ⟨i, rfl⟩; exact hv i
    exact this (hA₀ hf)
  have symK : ∀ j : Ω ≃ₐ[k] Ω, (∀ f ∈ K, j f = f) → ∀ f ∈ K, j.symm f = f := fun j hj f hf => by
    rw [AlgEquiv.symm_apply_eq]; exact (hj f hf).symm
  have symA : ∀ j : Ω ≃ₐ[k] Ω, (∀ i, j (a i) = a i) → ∀ i, j.symm (a i) = a i := fun j hj i => by
    rw [AlgEquiv.symm_apply_eq]; exact (hj i).symm
  have symI : ∀ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) → ∀ z, ‖j.symm z‖ = ‖z‖ := fun j hj z => by
    rw [← hj (j.symm z), AlgEquiv.apply_symm_apply]
  have hgK : ∀ f ∈ K, g f = f := hg.2.2.1
  refine ⟨preservesBallNorms_congr R₀ A₀ S S₀ g g' (agree g g' hgK hg'K fun i => (hg'v i).symm)
    (monomialBounds_of_torusAutomorphism hP1 hLF hChartPointsExtend Z D hL hT hTi hE0 hE hGn hb hsm hGa R₀ A₀ hBI hA₀ hMono hC2 S S₀ hS hS₀ hV
      (hG Z) g' hg'i hg'K hg'a hg's w hg'v' g₁ hT1), ?_⟩
  refine preservesBallNorms_congr R₀ A₀ S S₀ g.symm g'.symm (agree g.symm g'.symm (symK g hgK) (symK g' hg'K)
    fun i => by rw [hsv g hg.2.1 hcv i, hsv g' hg'a hg'v' i]) ?_
  exact monomialBounds_of_torusAutomorphism hP1 hLF hChartPointsExtend Z D hL hT hTi hE0 hE hGn hb hsm hGa R₀ A₀ hBI hA₀ hMono hC2 S S₀ hS hS₀ hV
    (hG Z) g'.symm (symI g' hg'i) (symK g' hg'K) (symA g' hg'a)
    (fun i => by rw [AlgEquiv.symm_apply_eq]; exact (hg's i).symm) w' (hsv g' hg'a hg'v') g₁.symm hT1'

end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
