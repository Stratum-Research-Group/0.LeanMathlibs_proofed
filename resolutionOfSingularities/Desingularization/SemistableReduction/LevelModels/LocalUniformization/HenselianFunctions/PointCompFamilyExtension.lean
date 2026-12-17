import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartRingAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem mem_adjoinParams_of_mem_chartRingAdjoin (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a := by
  intro z hz
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X ≤ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) :=
    sup_le (fun f hf => (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hf))
      (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i))
  exact hle hz

theorem norm_pointCompFamily (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hIso : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyPreservesGaussNorm Y) (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π) (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q)
    (z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X) : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily X t S hS π z‖ = ‖Qa ⟨z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z z.2⟩‖ := by
  obtain ⟨q, hq, hz⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_mvPolynomial_eq_of_mem_sup_adjoin X.C₁ a z.2
  have e : (⟨z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z z.2⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) = Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams q :=
    Subtype.ext (by rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.coe_evalTupleHom, ← hz])
  rw [e, hQa, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily_apply]
  exact hIso t S hS π hπ q hq _ (by show (FF t).g z = _; rw [hz])

theorem exists_algHom_extending_pointCompFamily (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hIso : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyPreservesGaussNorm Y) (t : Fin n) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hS : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π) (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q) :
    ∃ σ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω, (∀ z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, σ₁ ⟨z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z z.2⟩ = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily X t S hS π z) ∧
      ∀ x, ‖σ₁ x‖ = ‖Qa x‖ := by
  have hρ : ∀ z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.chartRingAdjoin X, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily X t S hS π z = 0 → z = 0 := by
    intro z h
    have h1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_pointCompFamily Y hIso t S hS π hπ Qa hQa z
    rw [h, norm_zero, eq_comm, norm_eq_zero] at h1
    have h2 := (map_eq_zero_iff Qa (RingHom.injective (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →+* Ω))).1 h1
    exact Subtype.ext (by simpa using congrArg Subtype.val h2)
  obtain ⟨σ₁, hσ₁⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_algHom_ext_of_forall_eq_div (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_eq_div_of_mem_adjoinParams X) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.pointCompFamily X t S hS π) hρ
  refine ⟨σ₁, hσ₁, fun x => ?_⟩
  obtain ⟨y, hy, z, hz, hz0, hx⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_eq_div_of_mem_adjoinParams X x x.2
  have e : x = (⟨y, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X y hy⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) / ⟨z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams_of_mem_chartRingAdjoin X z hz⟩ :=
    Subtype.ext (by rw [hx]; rfl)
  rw [e, map_div₀, map_div₀, norm_div, norm_div]
  have h1 := hσ₁ ⟨y, hy⟩
  have h2 := hσ₁ ⟨z, hz⟩
  rw [h1, h2, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_pointCompFamily Y hIso t S hS π hπ Qa hQa, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_pointCompFamily Y hIso t S hS π hπ Qa hQa]

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
