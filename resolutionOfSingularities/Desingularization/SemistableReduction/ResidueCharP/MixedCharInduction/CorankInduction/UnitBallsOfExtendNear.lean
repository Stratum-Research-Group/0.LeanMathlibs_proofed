import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtendNearProperty
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FirstPointsAndBalls
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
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
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
namespace DynamicalFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding FamilyMapsUnitBallsIntoUnitBalls ExistsHenselizationPointExtendingQ familyMapsUnitBallsIntoUnitBalls_of_extendNear
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem familyPreservesUnitBalls_of_extendNearProperty (hQP : ExistsHenselizationPoint (X := X) (Y := Y)) (hEN : ExtendNearProperty (X := X) (Y := Y)) : FamilyPreservesUnitBalls (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG Q Q' hQ hb
  obtain ⟨hLev, -, -, -, -, hE1, -, hb1, -, -, hB, hCo, hAΩ, hAk, hGa, -, -, hJ, -⟩ := id hH
  haveI := hCo; haveI := hAΩ; haveI := hAk
  rcases hb with rfl | ⟨π, π', hπ, ho, ho', hs⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  obtain ⟨g₁, hg₁⟩ := hJ t ht
  have hw := BallDynamics.CompatibleIsometry.isGround_normValuation_of_isLargeExtension hB
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, -, -, -⟩ := exists_subalgebra_eq_henselization_productChartRing (X := X) (existsProductChart hw)
    (chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hw)) hGK
  obtain ⟨ρ, hρ, hρQ, hρa, hρv⟩ := hQP Z D J R₀ A₀ hH S₂ hS₂'
  have hbQ : BallDynamics.SameUnitBall Z Q Q' := Or.inr ⟨π, π', hπ, ho, ho', hs⟩
  have hE : D.E1 Q := by rw [hE1]; exact hQ
  have hl : Q.1 ∈ X.Lev 1 := by
    have := D.b1_lev Q Q hE (D.b1_equiv.refl Q); rw [hLev] at this; exact mem_level_one_of_mem_level_six this.1
  have hl' : Q'.1 ∈ X.Lev 1 := by
    have := D.b1_lev Q Q' hE (by rw [hb1]; exact hbQ); rw [hLev] at this; exact mem_level_one_of_mem_level_six this.1
  obtain ⟨j, hj, -, hoj⟩ := hQ
  have e : π = (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (productChartRing Z.R₁ a).val := BallDynamics.GenericPush.eq_of_liesOver_of_norm_boundaryCoord Z π _ hπ.2 Q ho hoj
  subst e
  have hπ' := BallDynamics.GenericPush.isCentredPoint_of_inSameUnitBall hπ hs
  obtain ⟨E⟩ := nonempty_autStableHenselization hB Z t g₁ hg₁
  let σ₀ : E.S →ₐ[(Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))] Ω := ((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp E.S.val
  have hσ₀ : ∀ f, σ₀ f = j (f : Ω) := fun f => rfl
  have h₀ : E.IsPoint σ₀ := ⟨fun f => ⟨by rw [hσ₀, hj]; exact E.le1 _ f.2, fun hf => by rw [hσ₀, hj]; exact hf⟩,
    fun i => Fin.elim0 i⟩
  have hr₀ : E.restrictPoint σ₀ = (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (productChartRing Z.R₁ a).val := AlgHom.ext fun x => rfl
  have hr₀' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ₀) := hr₀ ▸ hπ
  obtain ⟨σ₁, h₁, hr₁, -, hcl⟩ := hEN Z g₁ E hB hCo hAΩ hAk σ₀ h₀ hr₀' π' (hr₀ ▸ hs) (fun i => σ₀ (E.parameter i))
    (fun i => by simp)
  have hr₁' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ₁) := hr₁ ▸ hπ'
  have hQR : ∀ f' : adjoinParams K ![Y.u], Y.Q f' ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c) := fun f' =>
    (le_sup_left : Y.Q.fieldRange ≤ adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩
  have hua : Y.u ∈ Y.Q.fieldRange := ⟨⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinParams K ![Y.u])
    (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩
  have g₁a : ∀ i, g₁ (a i) = a i := fun i => by
    have := apply_append_shiftVar_eq hg₁ (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have g₁u : g₁ Y.u = Y.u := by
    rw [hg₁.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) hua), Y.pushedFamily_apply_pushedVar.1 t]
  have g₁v := aut_apply_variables_eq Z g₁ g₁u hg₁.2.2.1
  have key : ∀ (bb : Bool) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S), (∀ z, ‖h z‖ = ‖z‖) → E.MovesBoundaryByUnits h →
      (∀ f' : adjoinParams K ![Y.u], h (Y.Q f') = (if bb then (Y.FF₁ t).g else (Y.FF₁ t).g.symm) (Y.Q f')) →
      (∀ i, h (a i) = a i) → (∀ i, h (BallDynamics.allVars Z i) = BallDynamics.allVars Z i) →
      BallDynamics.SameUnitBall Z (familyPoint Z bb t Q) (familyPoint Z bb t Q') := by
    intro bb h hh hi hr hQh hha hhv
    refine Or.inr ⟨E.restrictPoint (E.compAut h hh σ₀), E.restrictPoint (E.compAut h hh σ₁),
      BallDynamics.CompatibleIsometry.isCentredPoint_restrictPoint_compAut E h hh hi hr σ₀ h₀ hr₀', ?_, ?_,
      BallDynamics.CompatibleIsometry.inSameUnitBall_restrictPoint_compAut E h hh hr σ₀ σ₁ h₀ h₁ hr₀' (by rw [hr₀, hr₁]; exact hs) hcl⟩
    · exact liesOver_compAut_familyPoint Z t bb E h hh hQh hha hhv S₂ hS₂' hRa2 ρ hρ hρQ hρa hρv σ₀ h₀ hr₀' Q (hr₀ ▸ hoj) hl
    · exact liesOver_compAut_familyPoint Z t bb E h hh hQh hha hhv S₂ hS₂' hRa2 ρ hρ hρQ hρa hρv σ₁ h₁ hr₁' Q' (hr₁ ▸ ho') hl'
  exact ⟨key true g₁ E.gS hg₁.1 (movesBoundaryByUnits hg₁ E) (fun f' => hg₁.2.1 _ (hQR f')) g₁a g₁v,
    key false g₁.symm E.gS' (norm_symm_apply_eq hg₁) (movesBoundaryByUnits_symm hg₁ E E.gS')
      (fun f' => symm_eq_parameterFamily_aut_symm (Y.FF₁ t) g₁ hg₁.1 hg₁.2.1 _ ⟨f', rfl⟩)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (g₁a i).symm)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (g₁v i).symm)⟩

end
end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
