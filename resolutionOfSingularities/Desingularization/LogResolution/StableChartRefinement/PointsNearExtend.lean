import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.LiesOverFamilyMap
import Desingularization.LogResolution.StableChartRefinement.CompatibleAutomorphism
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

def PointsNearExtend : Prop := ∀ (Z : GaussExtension Y) (g : Ω ≃ₐ[k] Ω) (E : ChartDynamics.CompatibleAutomorphisms.InvariantHenselization Z g), IsLargeHahnField k Ω → CompleteSpace Ω →
  IsAlgClosed Ω → Desingularization.LogResolution.IsPerfectPrimeField k → ∀ (σ₀ : E.S →ₐ[k] Ω), E.IsPoint σ₀ → IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ₀) →
  ∀ (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω), IsInUnitBallOf Z.R₁.x (E.restrictToAdjoin σ₀) π → ∀ (t : Fin X.e → Ω),
    (∀ i, ‖t i - σ₀ (E.parameter i)‖ < 1) →
    ∃ σ, E.IsPoint σ ∧ E.restrictToAdjoin σ = π ∧ (∀ i, σ (E.parameter i) = t i) ∧ ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖σ f - σ₀ f‖ ≤ θ

theorem familyMapsUnitBalls_of_pointsNearExtend (hQP : ExistsPointOfHenselization (X := X) (Y := Y)) (hEN : PointsNearExtend (X := X) (Y := Y)) : FamilyMapsUnitBalls (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG Q Q' hQ hb
  obtain ⟨hLev, -, -, -, -, hE1, -, hb1, -, -, hB, hCo, hAΩ, hAk, hGa, -, -, hJ, -⟩ := id hH
  haveI := hCo; haveI := hAΩ; haveI := hAk
  rcases hb with rfl | ⟨π, π', hπ, ho, ho', hs⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  obtain ⟨g₁, hg₁⟩ := hJ t ht
  have hw := ChartDynamics.CompatibleAutomorphisms.normValuation_algebraMap_eq_one hB
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, -, -, -⟩ := exists_localHenselization_subalgebra_identityPoint (X := X) (existsProductChart hw)
    (chartHenselizationClosed_of_chartIsIntegrallyClosed hw (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw)) hGK
  obtain ⟨ρ, hρ, hρQ, hρa, hρv⟩ := hQP Z D J R₀ A₀ hH S₂ hS₂'
  have hbQ : ChartDynamics.SameChartBall Z Q Q' := Or.inr ⟨π, π', hπ, ho, ho', hs⟩
  have hE : D.E1 Q := by rw [hE1]; exact hQ
  have hl : Q.1 ∈ X.Lev 1 := by
    have := D.b1_lev Q Q hE (D.b1_equiv.refl Q); rw [hLev] at this; exact mem_pointLevel_one_of_mem_pointLevel_six this.1
  have hl' : Q'.1 ∈ X.Lev 1 := by
    have := D.b1_lev Q Q' hE (by rw [hb1]; exact hbQ); rw [hLev] at this; exact mem_pointLevel_one_of_mem_pointLevel_six this.1
  obtain ⟨j, hj, -, hoj⟩ := hQ
  have e : π = (j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val := ChartDynamics.GaussStableDynamics.eq_of_liesOver Z π _ hπ.2 Q ho hoj
  subst e
  have hπ' := ChartDynamics.GaussStableDynamics.isCentredPoint_of_isInUnitBallOf hπ hs
  obtain ⟨E⟩ := nonempty_invariantHenselization hB Z t g₁ hg₁
  let σ₀ : E.S →ₐ[k] Ω := (j : Ω →ₐ[k] Ω).comp E.S.val
  have hσ₀ : ∀ f, σ₀ f = j (f : Ω) := fun f => rfl
  have h₀ : E.IsPoint σ₀ := ⟨fun f => ⟨by rw [hσ₀, hj]; exact E.le1 _ f.2, fun hf => by rw [hσ₀, hj]; exact hf⟩,
    fun i => Fin.elim0 i⟩
  have hr₀ : E.restrictToAdjoin σ₀ = (j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val := AlgHom.ext fun x => rfl
  have hr₀' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ₀) := hr₀ ▸ hπ
  obtain ⟨σ₁, h₁, hr₁, -, hcl⟩ := hEN Z g₁ E hB hCo hAΩ hAk σ₀ h₀ hr₀' π' (hr₀ ▸ hs) (fun i => σ₀ (E.parameter i))
    (fun i => by simp)
  have hr₁' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ₁) := hr₁ ▸ hπ'
  have hQR : ∀ f' : adjoinTuple K ![Y.u], Y.Q f' ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) := fun f' =>
    (le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩
  have hua : Y.u ∈ Y.Q.fieldRange := ⟨⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
    (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩
  have g₁a : ∀ i, g₁ (a i) = a i := fun i => by
    have := apply_append_familyParams_eq hg₁ (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have g₁u : g₁ Y.u = Y.u := by
    rw [hg₁.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) hua), Y.pushedFamilies_apply_gaussVariable_eq.1 t]
  have g₁v := apply_variables_eq_of_fixes_gaussVars Z g₁ g₁u hg₁.2.2.1
  have key : ∀ (bb : Bool) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S), (∀ z, ‖h z‖ = ‖z‖) → E.MovesBoundaryByUnits h →
      (∀ f' : adjoinTuple K ![Y.u], h (Y.Q f') = (if bb then (Y.FF₁ t).g else (Y.FF₁ t).g.symm) (Y.Q f')) →
      (∀ i, h (a i) = a i) → (∀ i, h (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i) →
      ChartDynamics.SameChartBall Z (mapByFamily Z bb t Q) (mapByFamily Z bb t Q') := by
    intro bb h hh hi hr hQh hha hhv
    refine Or.inr ⟨E.restrictToAdjoin (E.compAutomorphism h hh σ₀), E.restrictToAdjoin (E.compAutomorphism h hh σ₁),
      ChartDynamics.CompatibleAutomorphisms.isCenteredPoint_restrictToAdjoin_compAutomorphism E h hh hi hr σ₀ h₀ hr₀', ?_, ?_,
      ChartDynamics.CompatibleAutomorphisms.isInUnitBallOf_compAutomorphism E h hh hr σ₀ σ₁ h₀ h₁ hr₀' (by rw [hr₀, hr₁]; exact hs) hcl⟩
    · exact liesOver_compAutomorphism_mapByFamily Z t bb E h hh hQh hha hhv S₂ hS₂' hRa2 ρ hρ hρQ hρa hρv σ₀ h₀ hr₀' Q (hr₀ ▸ hoj) hl
    · exact liesOver_compAutomorphism_mapByFamily Z t bb E h hh hQh hha hhv S₂ hS₂' hRa2 ρ hρ hρQ hρa hρv σ₁ h₁ hr₁' Q' (hr₁ ▸ ho') hl'
  exact ⟨key true g₁ E.gS hg₁.1 (movesBoundaryByUnits_of_isStableIsometricExtension hg₁ E) (fun f' => hg₁.2.1 _ (hQR f')) g₁a g₁v,
    key false g₁.symm E.gS' (norm_symm_apply_eq_of_isStableIsometricExtension hg₁) (movesBoundaryByUnits_symm_of_isStableIsometricExtension hg₁ E E.gS')
      (fun f' => symm_eq_automorphismFamily_symm (Y.FF₁ t) g₁ hg₁.1 hg₁.2.1 _ ⟨f', rfl⟩)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (g₁a i).symm)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (g₁v i).symm)⟩

end
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
