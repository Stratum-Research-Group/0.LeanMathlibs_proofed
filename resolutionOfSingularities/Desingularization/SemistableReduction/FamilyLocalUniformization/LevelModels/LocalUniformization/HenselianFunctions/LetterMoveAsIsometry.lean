import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.NormalizedParameterBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem restrictToChartRing_eq_comp_restrictPoint (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω) (j : Ω ≃ₐ[k] Ω) (hjP : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a, j f = P f) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) ((P.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X))) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) := by
  ext r
  show P ⟨((r : K) : Ω), _⟩ = j ((r : K) : Ω)
  rw [← hjP]

theorem letterMove_eq_isometry_comp_point (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hT : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.PointEqTransitionAtBase Y)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (h1S : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a ≤ S) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π)
    (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω) (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) (hPa : ∀ i, P ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i⟩ = a i)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ w, ‖j w‖ = ‖w‖) (hjP : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a, j f = P f)
    (z : Fin X.e → Ω) (hjz : ∀ i, j (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i) = z i) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) :
    X.mΘ true z (((P.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X))).comp (Subalgebra.inclusion Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart)) =
      (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp π).comp (Subalgebra.inclusion h1S) := by
  set π₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := (P.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X)) with hπ₂def
  have hπ₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) X.C₂.x π₂ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.isCentredPoint_of_norm_eq hB ha X.C₂ π₂ (fun f => hP _)
  have hlev : π₂.comp (Subalgebra.inclusion Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart) ∈ X.Lev 1 :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.level_subset_of_le X (by norm_num) (X.lev_top Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart π₂ hπ₂)
  have hmeq := (X.mΘ_eq Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) π₂ hπ₂).1 true z hz
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.restrictToChartRing_eq_comp_restrictPoint P j hjP] at hmeq
  have hσ : (fun i => ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) X.ν₂ * z i) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ (fun i => ((X.ν₂ : K) : Ω) * Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.normalizedParameter Y i) := by
    funext i
    simp only [RingHom.comp_apply, Function.comp_apply, map_mul]
    rw [← hjz i]; rfl
  rw [hσ, ← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.comp_evalPoint] at hmeq
  apply Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.productChartRing_algHom_ext X
  · intro f hf
    have hfK : f ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hf
    let b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ := ⟨⟨f, hfK⟩, hf⟩
    have key := congrArg (fun φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ →+* Ω => φ b) hmeq
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondExtension_comp_isometry X true _ hj _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.isAdmissiblePoint_evalPoint_restrictPoint X _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.norm_secondScale_mul_normalizedParameter_le_one Y)) b] at key
    let f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := IntermediateField.inclusion le_sup_left ⟨f, hfK⟩
    rw [hT b f' rfl] at key
    have e1 : X.mΘ true z (π₂.comp (Subalgebra.inclusion Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart)) ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hf⟩ =
        Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X) (X.mΘ true z (π₂.comp (Subalgebra.inclusion Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart))) b := rfl
    rw [e1, key]
    show j (Y.Q f') = j (π ⟨f, h1S (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hf)⟩)
    rw [hπ.2.1 f' ⟨f, h1S (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hf)⟩ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X hf) rfl]
  · intro i
    have h1 := ((X.map_apply_eq_of_eq_param _ hlev i ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ rfl).1 true z hz)
    rw [h1]
    show P ⟨a i, _⟩ = j (π ⟨a i, h1S (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i)⟩)
    rw [hπ.2.2 i _ rfl, hjP ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i⟩, hPa]

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
