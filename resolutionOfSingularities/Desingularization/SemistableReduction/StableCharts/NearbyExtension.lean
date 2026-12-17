import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FamilyPointComposition
import Desingularization.SemistableReduction.StableCharts.CompatibleAutomorphisms
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def ExtendsNearby : Prop := ∀ (Z : LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) (E : TowerExtensions.CompatibleAutomorphisms.StableHenselization Z g), LargeField k Ω → CompleteSpace Ω →
  IsAlgClosed Ω → Desingularization.PerfectBaseField k → ∀ (σ₀ : E.S →ₐ[k] Ω), E.IsPoint σ₀ → IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase σ₀) →
  ∀ (π : productChartRing Z.R₁ a →ₐ[k] Ω), InUnitBallOf Z.R₁.x (E.restrictBase σ₀) π → ∀ (t : Fin X.e → Ω),
    (∀ i, ‖t i - σ₀ (E.param i)‖ < 1) →
    ∃ σ, E.IsPoint σ ∧ E.restrictBase σ = π ∧ (∀ i, σ (E.param i) = t i) ∧ ∀ f, ‖σ f - σ₀ f‖ < 1

theorem familyPreservesUnitBalls_of_extendsNearby (hQP : ExistsSecondChartPoint (X := X) (Y := Y)) (hEN : ExtendsNearby (X := X) (Y := Y)) : FamilyPreservesUnitBalls (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG Q Q' hQ hb
  obtain ⟨hLev, -, -, -, -, hE1, -, hb1, -, -, hB, hCo, hAΩ, hAk, hGa, -, -, hJ, -⟩ := id hH
  haveI := hCo; haveI := hAΩ; haveI := hAk
  rcases hb with rfl | ⟨π, π', hπ, ho, ho', hs⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  obtain ⟨g₁, hg₁⟩ := hJ t ht
  have hw := TowerExtensions.CompatibleAutomorphisms.normValuation_algebraMap_eq_one hB
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, -, -, -⟩ := exists_localHenselization_secondChart_subalgebra (X := X) (existsProductChart hw)
    (chartHenselizationClosed_of_chartsIntegrallyClosed hw (Desingularization.SemistableReduction.Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw)) hGK
  obtain ⟨ρ, hρ, hρQ, hρa, hρv⟩ := hQP Z D J R₀ A₀ hH S₂ hS₂'
  have hbQ : TowerExtensions.SameUnitBall Z Q Q' := Or.inr ⟨π, π', hπ, ho, ho', hs⟩
  have hE : D.E1 Q := by rw [hE1]; exact hQ
  have hl : Q.1 ∈ X.Lev 1 := by
    have := D.b1_lev Q Q hE (D.b1_equiv.refl Q); rw [hLev] at this; exact mem_pointLevel_one_of_mem_pointLevel_six this.1
  have hl' : Q'.1 ∈ X.Lev 1 := by
    have := D.b1_lev Q Q' hE (by rw [hb1]; exact hbQ); rw [hLev] at this; exact mem_pointLevel_one_of_mem_pointLevel_six this.1
  obtain ⟨j, hj, -, hoj⟩ := hQ
  have e : π = (j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val := TowerExtensions.GenericShiftDynamics.eq_of_liesOver Z π _ hπ.2 Q ho hoj
  subst e
  have hπ' := TowerExtensions.GenericShiftDynamics.isCentredPoint_of_inUnitBallOf hπ hs
  obtain ⟨E⟩ := nonempty_stableHenselization hB Z t g₁ hg₁
  let σ₀ : E.S →ₐ[k] Ω := (j : Ω →ₐ[k] Ω).comp E.S.val
  have hσ₀ : ∀ f, σ₀ f = j (f : Ω) := fun f => rfl
  have h₀ : E.IsPoint σ₀ := ⟨fun f => ⟨by rw [hσ₀, hj]; exact E.le1 _ f.2, fun hf => by rw [hσ₀, hj]; exact hf⟩,
    fun i => Fin.elim0 i⟩
  have hr₀ : E.restrictBase σ₀ = (j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val := AlgHom.ext fun x => rfl
  have hr₀' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase σ₀) := hr₀ ▸ hπ
  obtain ⟨σ₁, h₁, hr₁, -, hcl⟩ := hEN Z g₁ E hB hCo hAΩ hAk σ₀ h₀ hr₀' π' (hr₀ ▸ hs) (fun i => σ₀ (E.param i))
    (fun i => by simp)
  have hr₁' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase σ₁) := hr₁ ▸ hπ'
  have hQR : ∀ f' : adjoinTuple K ![Y.u], Y.Q f' ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) := fun f' =>
    (le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩
  have hua : Y.u ∈ Y.Q.fieldRange := ⟨⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
    (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩
  have g₁a : ∀ i, g₁ (a i) = a i := fun i => by
    have := apply_append_eq_of_isCompatibleFirstExtension hg₁ (Fin.castAdd X.e i); rwa [Fin.append_left] at this
  have g₁u : g₁ Y.u = Y.u := by
    rw [hg₁.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) hua), Y.families_apply_generator_eq.1 t]
  have g₁v := map_variables_eq_of_map_parameter_eq_of_map_gaussVariables_eq Z g₁ g₁u hg₁.2.2.1
  have key : ∀ (bb : Bool) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S), (∀ z, ‖h z‖ = ‖z‖) → E.MovesBoundaryByUnits h →
      (∀ f' : adjoinTuple K ![Y.u], h (Y.Q f') = (if bb then (Y.FF₁ t).g else (Y.FF₁ t).g.symm) (Y.Q f')) →
      (∀ i, h (a i) = a i) → (∀ i, h (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i) →
      TowerExtensions.SameUnitBall Z (familyPoint Z bb t Q) (familyPoint Z bb t Q') := by
    intro bb h hh hi hr hQh hha hhv
    refine Or.inr ⟨E.restrictBase (E.compAut h hh σ₀), E.restrictBase (E.compAut h hh σ₁),
      TowerExtensions.CompatibleAutomorphisms.isCentredPoint_restrictBase_compAut E h hh hi hr σ₀ h₀ hr₀', ?_, ?_,
      TowerExtensions.CompatibleAutomorphisms.inUnitBallOf_restrictBase_compAut E h hh hr σ₀ σ₁ h₀ h₁ hr₀' (by rw [hr₀, hr₁]; exact hs) hcl⟩
    · exact liesOver_compAut_familyPoint Z t bb E h hh hQh hha hhv S₂ hS₂' hRa2 ρ hρ hρQ hρa hρv σ₀ h₀ hr₀' Q (hr₀ ▸ hoj) hl
    · exact liesOver_compAut_familyPoint Z t bb E h hh hQh hha hhv S₂ hS₂' hRa2 ρ hρ hρQ hρa hρv σ₁ h₁ hr₁' Q' (hr₁ ▸ ho') hl'
  exact ⟨key true g₁ E.gS hg₁.1 (movesBoundaryByUnits_of_isCompatibleFirstExtension hg₁ E) (fun f' => hg₁.2.1 _ (hQR f')) g₁a g₁v,
    key false g₁.symm E.gS' (norm_symm_apply_of_isCompatibleFirstExtension hg₁) (movesBoundaryByUnits_symm_of_isCompatibleFirstExtension hg₁ E E.gS')
      (fun f' => symm_eq_isometricFamily_symm (Y.FF₁ t) g₁ hg₁.1 hg₁.2.1 _ ⟨f', rfl⟩)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (g₁a i).symm)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (g₁v i).symm)⟩

end
end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
