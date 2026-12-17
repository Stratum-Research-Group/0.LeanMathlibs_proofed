import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.CompatibleAutomorphisms
import Desingularization.SemistableReduction.StableCharts.StableHenselizationExistence
import Desingularization.SemistableReduction.StableCharts.NearbyPointExtension
import Desingularization.SemistableReduction.StableCharts.GenericParameterPoints
import Desingularization.SemistableReduction.StableCharts.PointsLyingOverParameterAction
import Desingularization.SemistableReduction.StableCharts.GenericDynamicsAxioms
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace CompatibleAutomorphisms
open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem symm_apply_eq_self_of_apply_eq_self {g : Ω ≃ₐ[k] Ω} {z : Ω} (h : g z = z) : g.symm z = z := by
  rw [AlgEquiv.symm_apply_eq]; exact h.symm

theorem genericShiftMapsBallInto_of_isCompatibleAut (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (g : Ω ≃ₐ[k] Ω) (hg : IsCompatibleAut Z g) : GenericShiftDynamics.GenericShiftMapsBallInto Z := by
  obtain ⟨E⟩ := nonempty_stableHenselization hB Z g hg
  intro Q c c' Q' hQ hc hcc hb
  obtain ⟨j, hj, hja, ho⟩ := hQ
  have hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) := isCentredPoint_isometry_comp hB Y Z.R₁ j hj
  obtain ⟨σ₀, h₀, hr₀, hc₀⟩ := exists_isPoint_restrictBase_eq_comp_of_isGenericParameter hB E j hj hja Q ho c hc
  have key : ∃ π', IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π' ∧ LiesOver Z π' Q' ∧
      InUnitBallOf Z.R₁.x ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) π' := by
    rcases hb with rfl | ⟨π₁, π₁', hπ₁, ho₁, ho₁', hs⟩
    · exact ⟨_, hπ, ho, inUnitBallOf_refl _ hπ⟩
    · have e : π₁ = (j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val := eq_of_liesOver Z π₁ _ hπ₁.2 Q ho₁ ho
      subst e
      exact ⟨π₁', isCentredPoint_of_inUnitBallOf hπ₁ hs, ho₁', hs⟩
  obtain ⟨π', hπ', ho', hs'⟩ := key
  have hr₀' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase σ₀) := hr₀ ▸ hπ
  have hc1 : ∀ i, ‖c i * Q.2 0‖ ≤ 1 := hc.2.1
  obtain ⟨σ₁, h₁, hr₁, hc₁, hcl⟩ := exists_isPoint_extension_near hB E σ₀ h₀ hr₀' π' (hr₀ ▸ hs') (fun i => c' i * Q'.2 0)
    (fun i => by rw [hc₀ i]; exact norm_translate_sub_lt_one_of_inUnitBallOf _ π' hπ hs' Q Q' ho ho' c c' hc1 hcc i)
  have hgc' : IsGenericParameter Z Q c' := isGenericParameter_of_sub_mem_tinyBall Z Q c c' hc hcc
  refine Or.inr ⟨E.restrictBase (E.compAut g E.gS σ₀), E.restrictBase (E.compAut g E.gS σ₁),
    isCentredPoint_restrictBase_compAut E g E.gS hg.1 (movesBoundaryByUnits_of_isCompatibleAut hg E) σ₀ h₀ hr₀', ?_, ?_,
    inUnitBallOf_restrictBase_compAut E g E.gS (movesBoundaryByUnits_of_isCompatibleAut hg E) σ₀ σ₁ h₀ h₁ hr₀' (by rw [hr₀, hr₁]; exact hs') hcl⟩
  · exact liesOver_compAut_actParameter hB hGaussTupleAdjoin hGQ hg E σ₀ h₀ hr₀' Q (hr₀ ▸ ho) c hc₀ (mem_normBall_of_isGenericParameter Z Q c hc)
  · exact liesOver_compAut_actParameter hB hGaussTupleAdjoin hGQ hg E σ₁ h₁ (hr₁ ▸ hπ') Q' (hr₁ ▸ ho') c' hc₁ (mem_normBall_of_isGenericParameter Z Q c' hgc')

theorem genericShiftMapsBallOnto_of_isCompatibleAut (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (g : Ω ≃ₐ[k] Ω) (hg : IsCompatibleAut Z g) : GenericShiftDynamics.GenericShiftMapsBallOnto Z := by
  obtain ⟨E⟩ := nonempty_stableHenselization hB Z g hg
  intro Q c c' Q'' hQ hc hcc hb
  obtain ⟨j, hj, hja, ho⟩ := hQ
  have hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) := isCentredPoint_isometry_comp hB Y Z.R₁ j hj
  obtain ⟨σ₀, h₀, hr₀, hc₀⟩ := exists_isPoint_restrictBase_eq_comp_of_isGenericParameter hB E j hj hja Q ho c hc
  have hr₀' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase σ₀) := hr₀ ▸ hπ
  have hgc' : IsGenericParameter Z Q c' := isGenericParameter_of_sub_mem_tinyBall Z Q c c' hc hcc
  have hρ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase (E.compAut g E.gS σ₀)) :=
    isCentredPoint_restrictBase_compAut E g E.gS hg.1 (movesBoundaryByUnits_of_isCompatibleAut hg E) σ₀ h₀ hr₀'
  have hoρ : LiesOver Z (E.restrictBase (E.compAut g E.gS σ₀)) (actParameter Z true c Q) :=
    liesOver_compAut_actParameter hB hGaussTupleAdjoin hGQ hg E σ₀ h₀ hr₀' Q (hr₀ ▸ ho) c hc₀ (mem_normBall_of_isGenericParameter Z Q c hc)
  have key : ∃ ρ'', IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x ρ'' ∧ LiesOver Z ρ'' Q'' ∧
      InUnitBallOf Z.R₁.x (E.restrictBase (E.compAut g E.gS σ₀)) ρ'' := by
    rcases hb with rfl | ⟨π₁, π₁', hπ₁, ho₁, ho₁', hs⟩
    · exact ⟨_, hρ, hoρ, inUnitBallOf_refl _ hρ⟩
    · have e : π₁ = E.restrictBase (E.compAut g E.gS σ₀) := eq_of_liesOver Z π₁ _ hπ₁.2 _ ho₁ hoρ
      subst e
      exact ⟨π₁', isCentredPoint_of_inUnitBallOf hπ₁ hs, ho₁', hs⟩
  obtain ⟨ρ'', hρ'', ho'', hs''⟩ := key
  have hτ₀ : E.IsPoint (E.compAut g E.gS σ₀) := isPoint_compAut E g E.gS hg.1 σ₀ h₀
  have hτc : ∀ i, E.compAut g E.gS σ₀ (E.param i) = c i * (actParameter Z true c Q).2 0 := by
    intro i
    rw [StableHenselization.compAut_apply]
    show _ = c i * Q.2 0
    rw [← hc₀ i]
    exact congrArg σ₀ (Subtype.ext (apply_translationVariables_eq_of_isCompatibleAut hg i))
  obtain ⟨τ, hτ, hrτ, hcτ, hclτ⟩ := exists_isPoint_extension_near hB E _ hτ₀ hρ ρ'' hs'' (fun i => c' i * Q''.2 0)
    (fun i => by rw [hτc i]; exact norm_translate_sub_lt_one_of_inUnitBallOf _ ρ'' hρ hs'' _ Q'' hoρ ho'' c c' hc.2.1 hcc i)
  have hsiso : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by rw [← hg.1 (g.symm y), AlgEquiv.apply_symm_apply]
  have hσs : E.IsPoint (E.compAut g.symm E.gS' τ) := isPoint_compAut E g.symm E.gS' hsiso τ hτ
  have hπs : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase (E.compAut g.symm E.gS' τ)) :=
    isCentredPoint_restrictBase_compAut E g.symm E.gS' hsiso (movesBoundaryByUnits_symm_of_isCompatibleAut hg E) τ hτ (hrτ ▸ hρ'')
  obtain ⟨Ps, hPs⟩ := exists_liesOver hB hGaussTupleAdjoin hGQ _ hπs
  have h1 : E.compAut g.symm E.gS' (E.compAut g E.gS σ₀) = σ₀ := by
    ext f; simp only [StableHenselization.compAut_apply]; exact congrArg σ₀ (Subtype.ext (AlgEquiv.apply_symm_apply g _))
  have hsame : InUnitBallOf Z.R₁.x ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) (E.restrictBase (E.compAut g.symm E.gS' τ)) := by
    have := inUnitBallOf_restrictBase_compAut E g.symm E.gS' (movesBoundaryByUnits_symm_of_isCompatibleAut hg E) _ τ hτ₀ hτ hρ (by rw [hrτ]; exact hs'') hclτ
    rwa [h1, hr₀] at this
  have hu : Ps.2 0 = Q''.2 0 := by
    rw [← hPs.2 0 ⟨parameterAndGaussVariables Z 0, variables_mem_productChartRing Z 0⟩ rfl, ← ho''.2 0 ⟨parameterAndGaussVariables Z 0, variables_mem_productChartRing Z 0⟩ rfl, ← hrτ]
    simp only [StableHenselization.restrictBase_apply, StableHenselization.compAut_apply]
    exact congrArg τ (Subtype.ext (by simp only [variables_zero]; exact symm_apply_eq_self_of_apply_eq_self (apply_parameter_eq_of_isCompatibleAut hg)))
  have hcs : ∀ i, E.compAut g.symm E.gS' τ (E.param i) = c' i * Ps.2 0 := by
    intro i
    rw [StableHenselization.compAut_apply, hu, ← hcτ i]
    exact congrArg τ (Subtype.ext (symm_apply_eq_self_of_apply_eq_self (apply_translationVariables_eq_of_isCompatibleAut hg i)))
  have hov := liesOver_compAut_actParameter hB hGaussTupleAdjoin hGQ hg E _ hσs hπs Ps hPs c' hcs (mem_normBall_of_isGenericParameter Z Q c' hgc')
  have h2 : E.compAut g E.gS (E.compAut g.symm E.gS' τ) = τ := by
    ext f; simp only [StableHenselization.compAut_apply]; exact congrArg τ (Subtype.ext (AlgEquiv.symm_apply_apply g _))
  rw [h2, hrτ] at hov
  exact ⟨Ps, Or.inr ⟨_, _, hπ, ho, hPs, hsame⟩, point_eq_of_liesOver ρ'' _ _ hov ho''⟩

theorem genericShiftMapsBallInto_of_exists_aut (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hg : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
      (∀ i, g (Z.b i) = Z.b i) ∧ IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) : GenericShiftDynamics.GenericShiftMapsBallInto Z := by
  obtain ⟨g, hg⟩ := hg
  exact genericShiftMapsBallInto_of_isCompatibleAut hB Z hGaussTupleAdjoin hGQ g hg

theorem genericShiftMapsBallOnto_of_exists_aut (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hg : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
      (∀ i, g (Z.b i) = Z.b i) ∧ IsStableInHenselization Z.R₁ (Fin.append a Y.c) g) : GenericShiftDynamics.GenericShiftMapsBallOnto Z := by
  obtain ⟨g, hg⟩ := hg
  exact genericShiftMapsBallOnto_of_isCompatibleAut hB Z hGaussTupleAdjoin hGQ g hg

end
end CompatibleAutomorphisms
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
