import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.FamilyPointLiesOver
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.MovesBoundaryByUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

def ExtendNearProperty : Prop := ∀ (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω → CompleteSpace Ω →
  IsAlgClosed Ω → Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k → ∀ (σ₀ : E.S →ₐ[(Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))] Ω), E.IsPoint σ₀ → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ₀) →
  ∀ (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x (E.restrictPoint σ₀) π → ∀ (t : Fin X.e → Ω),
    (∀ i, ‖t i - σ₀ (E.parameter i)‖ < 1) →
    ∃ σ, E.IsPoint σ ∧ E.restrictPoint σ = π ∧ (∀ i, σ (E.parameter i) = t i) ∧ ∀ f, ‖σ f - σ₀ f‖ < 1

theorem familyMapsUnitBallsIntoUnitBalls_of_extendNear (hQP : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.ExistsHenselizationPointExtendingQ (X := X) (Y := Y)) (hEN : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.ExtendNearProperty (X := X) (Y := Y)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.FamilyMapsUnitBallsIntoUnitBalls (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG Q Q' hQ hb
  obtain ⟨hLev, -, -, -, -, hE1, -, hb1, -, -, hB, hCo, hAΩ, hAk, hGa, -, -, hJ, -⟩ := id hH
  haveI := hCo; haveI := hAΩ; haveI := hAk
  rcases hb with rfl | ⟨π, π', hπ, ho, ho', hs⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  obtain ⟨g₁, hg₁⟩ := hJ t ht
  have hw := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isGround_normValuation_of_isLargeExtension hB
  have hGK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, -, -, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.exists_subalgebra_eq_henselization_productChartRing (X := X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.existsProductChart hw)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartHenselizationIsLocalIdempotent_of_chartRingsNormal hw (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hw)) hGK
  obtain ⟨ρ, hρ, hρQ, hρa, hρv⟩ := hQP Z D J R₀ A₀ hH S₂ hS₂'
  have hbQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.SameUnitBall Z Q Q' := Or.inr ⟨π, π', hπ, ho, ho', hs⟩
  have hE : D.E1 Q := by rw [hE1]; exact hQ
  have hl : Q.1 ∈ X.Lev 1 := by
    have := D.b1_lev Q Q hE (D.b1_equiv.refl Q); rw [hLev] at this; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.mem_level_one_of_mem_level_six this.1
  have hl' : Q'.1 ∈ X.Lev 1 := by
    have := D.b1_lev Q Q' hE (by rw [hb1]; exact hbQ); rw [hLev] at this; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.mem_level_one_of_mem_level_six this.1
  obtain ⟨j, hj, -, hoj⟩ := hQ
  have e : π = (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.eq_of_liesOver_of_norm_boundaryCoord Z π _ hπ.2 Q ho hoj
  subst e
  have hπ' := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_inSameUnitBall hπ hs
  obtain ⟨E⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.nonempty_autStableHenselization hB Z t g₁ hg₁
  let σ₀ : E.S →ₐ[(Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))] Ω := ((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp E.S.val
  have hσ₀ : ∀ f, σ₀ f = j (f : Ω) := fun f => rfl
  have h₀ : E.IsPoint σ₀ := ⟨fun f => ⟨by rw [hσ₀, hj]; exact E.le1 _ f.2, fun hf => by rw [hσ₀, hj]; exact hf⟩,
    fun i => Fin.elim0 i⟩
  have hr₀ : E.restrictPoint σ₀ = (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val := AlgHom.ext fun x => rfl
  have hr₀' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ₀) := hr₀ ▸ hπ
  obtain ⟨σ₁, h₁, hr₁, -, hcl⟩ := hEN Z g₁ E hB hCo hAΩ hAk σ₀ h₀ hr₀' π' (hr₀ ▸ hs) (fun i => σ₀ (E.parameter i))
    (fun i => by simp)
  have hr₁' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ₁) := hr₁ ▸ hπ'
  have hQR : ∀ f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], Y.Q f' ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) := fun f' =>
    (le_sup_left : Y.Q.fieldRange ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩
  have hua : Y.u ∈ Y.Q.fieldRange := ⟨⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u])
    (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩
  have g₁a : ∀ i, g₁ (a i) = a i := fun i => by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.apply_append_shiftVar_eq hg₁ (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have g₁u : g₁ Y.u = Y.u := by
    rw [hg₁.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) hua), Y.pushedFamily_apply_pushedVar.1 t]
  have g₁v := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.aut_apply_variables_eq Z g₁ g₁u hg₁.2.2.1
  have key : ∀ (bb : Bool) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S), (∀ z, ‖h z‖ = ‖z‖) → E.MovesBoundaryByUnits h →
      (∀ f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], h (Y.Q f') = (if bb then (Y.FF₁ t).g else (Y.FF₁ t).g.symm) (Y.Q f')) →
      (∀ i, h (a i) = a i) → (∀ i, h (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) →
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.SameUnitBall Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.familyPoint Z bb t Q) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.familyPoint Z bb t Q') := by
    intro bb h hh hi hr hQh hha hhv
    refine Or.inr ⟨E.restrictPoint (E.compAut h hh σ₀), E.restrictPoint (E.compAut h hh σ₁),
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isCentredPoint_restrictPoint_compAut E h hh hi hr σ₀ h₀ hr₀', ?_, ?_,
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.inSameUnitBall_restrictPoint_compAut E h hh hr σ₀ σ₁ h₀ h₁ hr₀' (by rw [hr₀, hr₁]; exact hs) hcl⟩
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.liesOver_compAut_familyPoint Z t bb E h hh hQh hha hhv S₂ hS₂' hRa2 ρ hρ hρQ hρa hρv σ₀ h₀ hr₀' Q (hr₀ ▸ hoj) hl
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.liesOver_compAut_familyPoint Z t bb E h hh hQh hha hhv S₂ hS₂' hRa2 ρ hρ hρQ hρa hρv σ₁ h₁ hr₁' Q' (hr₁ ▸ ho') hl'
  exact ⟨key true g₁ E.gS hg₁.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.movesBoundaryByUnits hg₁ E) (fun f' => hg₁.2.1 _ (hQR f')) g₁a g₁v,
    key false g₁.symm E.gS' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.norm_symm_apply_eq hg₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.movesBoundaryByUnits_symm hg₁ E E.gS')
      (fun f' => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.symm_eq_parameterFamily_aut_symm (Y.FF₁ t) g₁ hg₁.1 hg₁.2.1 _ ⟨f', rfl⟩)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (g₁a i).symm)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (g₁v i).symm)⟩

end
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
