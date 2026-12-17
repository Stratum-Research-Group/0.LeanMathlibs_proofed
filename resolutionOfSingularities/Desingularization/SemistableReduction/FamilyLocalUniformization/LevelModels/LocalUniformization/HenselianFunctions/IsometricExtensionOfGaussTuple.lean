import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutionHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TranscendenceDegree
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem productChartRing_algHom_ext (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (π π' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (h1 : ∀ f (hf : f ∈ X.C₁.R), π ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hf⟩ = π' ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hf⟩)
    (h2 : ∀ i, π ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ = π' ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩) : π = π' := by
  have hS : X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.equalizerSubalgebra π π' := by
    refine sup_le (fun f hf => (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_iff π π').2 ⟨_, h1 f hf⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_iff π π').2 ⟨_, h2 i⟩
  refine AlgHom.ext fun z => ?_
  obtain ⟨_, h⟩ := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_iff π π').1 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_equalizerSubalgebra_of_eq_centerSubalgebra π π' rfl hS z z.2)
  exact h

theorem norm_le_one_of_mem_productChartRing (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) {L : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L)
    (f : Ω) (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a) : ‖f‖ ≤ 1 := by
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuation_le_one_of_mem_centerSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.valuation_le_one_of_mem_sup_adjoin (fun g hg => C.valuation_le_one hg)
    (s := Set.range a) (by rintro _ ⟨i, rfl⟩; rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply]; exact_mod_cast (ha i))) f hf
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] at h
  exact_mod_cast h

theorem isCentredPoint_of_norm_eq (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) {L : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L)
    (π : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : ∀ f, ‖π f‖ = ‖(f : Ω)‖) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a) C.x π := by
  refine ⟨fun f => ?_, fun i f hf => by rw [hπ, hf]⟩
  rw [hπ]
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.norm_le_one_of_mem_productChartRing hB ha C f f.2, id⟩

theorem exists_isometric_algEquiv_extend_of_isGaussTuple (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) {L : IntermediateField k Ω} (hL : Algebra.trdeg k L < Cardinal.aleph0) (P : L →ₐ[k] Ω)
    (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) {e : ℕ} (z z' : Fin e → Ω) (r : Fin e → ℝ≥0) (hr : ∀ i, 0 < r i)
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val z r) (hG' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) P z' r) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧ (∀ f : L, j f = P f) ∧ ∀ i, j (z i) = z' i := by
  have hM2 : ∀ i, z i ∈ L ⊔ adjoin k (Set.range z) := fun i =>
    (le_sup_right : adjoin k (Set.range z) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  obtain ⟨ψ, h1, h2, h3⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.exists_isometric_extension_of_isGaussTuple (le_sup_left : L ≤ L ⊔ adjoin k (Set.range z)) hM2 le_rfl
    hr hG hP hG'
  have htr := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.JacobianBound.trdeg_adjoinParams_le L z).trans_lt (Cardinal.add_lt_aleph0 hL (Cardinal.natCast_lt_aleph0))
  obtain ⟨j, hj, hjψ⟩ := hB.ext (L ⊔ adjoin k (Set.range z)) htr ψ h3
  refine ⟨j, hj, fun f => ?_, fun i => ?_⟩
  · have := hjψ (IntermediateField.inclusion le_sup_left f)
    rw [h1] at this
    exact this
  · have := hjψ ⟨z i, hM2 i⟩
    rw [h2] at this
    exact this

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions
