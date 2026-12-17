import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.MovesBoundaryByUnits
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.AutStableHenselizationNonempty
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.PointNearRestriction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.PointCompParameter
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CompAutLiesOver
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericPushProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace CompatibleIsometry
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem symm_apply_eq_of_apply_eq {g : Ω ≃ₐ[k] Ω} {z : Ω} (h : g z = z) : g.symm z = z := by
  rw [AlgEquiv.symm_apply_eq]
  exact h.symm

theorem pushMapsUnitBallInto_of_isCompatibleIsometry (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (g : Ω ≃ₐ[k] Ω) (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.PushMapsUnitBallInto Z := by
  obtain ⟨E⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.nonempty_autStableHenselization hB Z g hg
  intro Q c c' Q' hQ hc hcc hb
  obtain ⟨j, hj, hja, ho⟩ := hQ
  have hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x
      ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val) :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_isometry hB Y Z.R₁ j hj
  obtain ⟨σ₀, h₀, hr₀, hc₀⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.exists_isPoint_restrictPoint_eq_comp_parameter hB E j hj hja Q ho c hc
  have key : ∃ π', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π' ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z π' Q' ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x
        ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val) π' := by
    rcases hb with rfl | ⟨π₁, π₁', hπ₁, ho₁, ho₁', hs⟩
    · exact ⟨_, hπ, ho, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.inSameUnitBall_refl _ hπ⟩
    · have e : π₁ =
          (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val :=
        Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.eq_of_liesOver_of_norm_boundaryCoord Z π₁ _ hπ₁.2 Q ho₁ ho
      subst e
      exact ⟨π₁', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_inSameUnitBall hπ₁ hs, ho₁', hs⟩
  obtain ⟨π', hπ', ho', hs'⟩ := key
  have hr₀' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ₀) := hr₀ ▸ hπ
  have hc1 : ∀ i, ‖c i * Q.2 0‖ ≤ 1 := hc.2.1
  obtain ⟨σ₁, h₁, hr₁, hc₁, hcl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.exists_isPoint_restrictPoint_eq_of_near hB E σ₀ h₀ hr₀' π' (hr₀ ▸ hs') (fun i => c' i * Q'.2 0)
    (fun i => by rw [hc₀ i]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_mul_sub_lt_one_of_inSameUnitBall _ π' hπ hs' Q Q' ho ho' c c' hc1 hcc i)
  have hgc' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z Q c' := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isGenericParameter_of_sub_mem Z Q c c' hc hcc
  refine Or.inr ⟨E.restrictPoint (E.compAut g E.gS σ₀), E.restrictPoint (E.compAut g E.gS σ₁),
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isCentredPoint_restrictPoint_compAut E g E.gS hg.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.movesBoundaryByUnits_of_isCompatibleIsometry hg E) σ₀ h₀ hr₀', ?_, ?_,
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.inSameUnitBall_restrictPoint_compAut E g E.gS (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.movesBoundaryByUnits_of_isCompatibleIsometry hg E) σ₀ σ₁ h₀ h₁ hr₀' (by rw [hr₀, hr₁]; exact hs') hcl⟩
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.liesOver_compAut_theta hB hIsGaussTuple hGQ hg E σ₀ h₀ hr₀' Q (hr₀ ▸ ho) c hc₀ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_closedBallSubgroup_of_isGenericParameter Z Q c hc)
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.liesOver_compAut_theta hB hIsGaussTuple hGQ hg E σ₁ h₁ (hr₁ ▸ hπ') Q' (hr₁ ▸ ho') c' hc₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_closedBallSubgroup_of_isGenericParameter Z Q c' hgc')

theorem pushMapsUnitBallOnto_of_isCompatibleIsometry (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (g : Ω ≃ₐ[k] Ω) (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.PushMapsUnitBallOnto Z := by
  obtain ⟨E⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.nonempty_autStableHenselization hB Z g hg
  intro Q c c' Q'' hQ hc hcc hb
  obtain ⟨j, hj, hja, ho⟩ := hQ
  have hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x
      ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val) :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_isometry hB Y Z.R₁ j hj
  obtain ⟨σ₀, h₀, hr₀, hc₀⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.exists_isPoint_restrictPoint_eq_comp_parameter hB E j hj hja Q ho c hc
  have hr₀' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ₀) := hr₀ ▸ hπ
  have hgc' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z Q c' := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isGenericParameter_of_sub_mem Z Q c c' hc hcc
  have hρ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint (E.compAut g E.gS σ₀)) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isCentredPoint_restrictPoint_compAut E g E.gS hg.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.movesBoundaryByUnits_of_isCompatibleIsometry hg E) σ₀ h₀ hr₀'
  have hoρ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z (E.restrictPoint (E.compAut g E.gS σ₀)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true c Q) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.liesOver_compAut_theta hB hIsGaussTuple hGQ hg E σ₀ h₀ hr₀' Q (hr₀ ▸ ho) c hc₀ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_closedBallSubgroup_of_isGenericParameter Z Q c hc)
  have key : ∃ ρ'', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x ρ'' ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z ρ'' Q'' ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x (E.restrictPoint (E.compAut g E.gS σ₀)) ρ'' := by
    rcases hb with rfl | ⟨π₁, π₁', hπ₁, ho₁, ho₁', hs⟩
    · exact ⟨_, hρ, hoρ, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.inSameUnitBall_refl _ hρ⟩
    · have e : π₁ = E.restrictPoint (E.compAut g E.gS σ₀) := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.eq_of_liesOver_of_norm_boundaryCoord Z π₁ _ hπ₁.2 _ ho₁ hoρ
      subst e
      exact ⟨π₁', Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_inSameUnitBall hπ₁ hs, ho₁', hs⟩
  obtain ⟨ρ'', hρ'', ho'', hs''⟩ := key
  have hτ₀ : E.IsPoint (E.compAut g E.gS σ₀) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isPoint_compAut E g E.gS hg.1 σ₀ h₀
  have hτc : ∀ i, E.compAut g E.gS σ₀ (E.parameter i) = c i * (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true c Q).2 0 := by
    intro i
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply]
    show _ = c i * Q.2 0
    rw [← hc₀ i]
    exact congrArg σ₀ (Subtype.ext (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isCompatibleIsometry_apply_shiftVar hg i))
  obtain ⟨τ, hτ, hrτ, hcτ, hclτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.exists_isPoint_restrictPoint_eq_of_near hB E _ hτ₀ hρ ρ'' hs'' (fun i => c' i * Q''.2 0)
    (fun i => by rw [hτc i]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.norm_mul_sub_lt_one_of_inSameUnitBall _ ρ'' hρ hs'' _ Q'' hoρ ho'' c c' hc.2.1 hcc i)
  have hsiso : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    rw [← hg.1 (g.symm y), AlgEquiv.apply_symm_apply]
  have hσs : E.IsPoint (E.compAut g.symm E.gS' τ) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isPoint_compAut E g.symm E.gS' hsiso τ hτ
  have hπs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint (E.compAut g.symm E.gS' τ)) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isCentredPoint_restrictPoint_compAut E g.symm E.gS' hsiso (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.movesBoundaryByUnits_symm_of_isCompatibleIsometry hg E) τ hτ (hrτ ▸ hρ'')
  obtain ⟨Ps, hPs⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.exists_liesOver hB hIsGaussTuple hGQ _ hπs
  have h1 : E.compAut g.symm E.gS' (E.compAut g E.gS σ₀) = σ₀ := by
    ext f
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply]
    exact congrArg σ₀ (Subtype.ext (AlgEquiv.apply_symm_apply g _))
  have hsame : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x
      ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val)
      (E.restrictPoint (E.compAut g.symm E.gS' τ)) := by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.inSameUnitBall_restrictPoint_compAut E g.symm E.gS' (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.movesBoundaryByUnits_symm_of_isCompatibleIsometry hg E) _ τ hτ₀ hτ hρ (by rw [hrτ]; exact hs'') hclτ
    rwa [h1, hr₀] at this
  have hu : Ps.2 0 = Q''.2 0 := by
    rw [← hPs.2 0 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z 0⟩ rfl, ← ho''.2 0 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z 0⟩ rfl, ← hrτ]
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply]
    exact congrArg τ (Subtype.ext (by simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.symm_apply_eq_of_apply_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.apply_distinguishedVar_of_isCompatibleIsometry hg)))
  have hcs : ∀ i, E.compAut g.symm E.gS' τ (E.parameter i) = c' i * Ps.2 0 := by
    intro i
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply, hu, ← hcτ i]
    exact congrArg τ (Subtype.ext (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.symm_apply_eq_of_apply_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.isCompatibleIsometry_apply_shiftVar hg i)))
  have hov := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.liesOver_compAut_theta hB hIsGaussTuple hGQ hg E _ hσs hπs Ps hPs c' hcs (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_closedBallSubgroup_of_isGenericParameter Z Q c' hgc')
  have h2 : E.compAut g E.gS (E.compAut g.symm E.gS' τ) = τ := by
    ext f
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply]
    exact congrArg τ (Subtype.ext (AlgEquiv.symm_apply_apply g _))
  rw [h2, hrτ] at hov
  exact ⟨Ps, Or.inr ⟨_, _, hπ, ho, hPs, hsame⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.liesOver_unique ρ'' _ _ hov ho''⟩

theorem pushMapsUnitBallInto_of_exists_isometry (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hg : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
      (∀ i, g (Z.b i) = Z.b i) ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStable Z.R₁ (Fin.append a Y.c) g) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.PushMapsUnitBallInto Z := by
  obtain ⟨g, hg⟩ := hg
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.pushMapsUnitBallInto_of_isCompatibleIsometry hB Z hIsGaussTuple hGQ g hg

theorem pushMapsUnitBallOnto_of_exists_isometry (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hIsGaussTuple : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (hg : ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧
      (∀ i, g (Z.b i) = Z.b i) ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsStable Z.R₁ (Fin.append a Y.c) g) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.PushMapsUnitBallOnto Z := by
  obtain ⟨g, hg⟩ := hg
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.pushMapsUnitBallOnto_of_isCompatibleIsometry hB Z hIsGaussTuple hGQ g hg

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
