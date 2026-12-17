import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartBasePoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem restrictToChartRing_val_eq_restrictPoint : restrictToChartRing X.C₂ (ring_le_productChartRing X.C₂) (productChartRing X.C₂ a).val = restrictPoint K.val (chartSubring X.C₂) :=
  RingHom.ext restrictToChartRing_val_apply

theorem letterMove_basePoint_apply_eq_secondExtension (hga : IsGaussTuple (normValuation Ω) K.val a 1) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ)
    (f : productChartRing X.C₁ a) (b : chartSubring X.C₁) (hf : (f : Ω) = ((b : K) : Ω)) :
    X.mΘ true s (basePoint X) f = X.T₂ true (evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b := by
  have e := letterMove_comp_inclusion_apply_eq_secondExtension (X := X) (productChartRing X.C₂ a).val (isCentredPoint_productChartRing_val hga) s hs f b hf
  rw [restrictToChartRing_val_eq_restrictPoint] at e
  exact e

theorem letterMove_basePoint_eq_comp_inclusion (hB : IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (Y : PushedEmbedding X)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (π : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hπ1 : ∀ (z : productChartRing X.C₂ a) (f : K), (z : Ω) = f → π z = restrictedPoint Y f)
    (hπ2 : ∀ i (z : productChartRing X.C₂ a), (z : Ω) = a i → π z = a i) :
    X.mΘ true (fun i => Y.s' i / Y.u) (basePoint X) = π.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) := by
  have hs : ∀ i, ‖Y.s' i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius_of_norm_le_one Y (fun i => (norm_shiftParams Y i).le)
  refine productChartRing_hom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_)
  · let b : chartSubring X.C₁ := ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_ring hf⟩, hf⟩
    rw [letterMove_basePoint_apply_eq_secondExtension hga _ hs f b rfl, secondExtension_evalPoint_eq_fourthExtension hB _ hs b (Subring.inclusion (chartSubring_firstChart_le_thirdChart X) b) rfl,
      ← Y.Q_eq (Subring.inclusion (chartSubring_firstChart_le_thirdChart X) b) (IntermediateField.inclusion le_sup_left (b : K)) rfl,
      AlgHom.comp_apply]
    exact (hπ1 (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f) (b : K) (by rw [Subalgebra.coe_inclusion])).symm
  · rw [((X.map_apply_eq_of_eq_param (basePoint X) (level_antitone X (by norm_num) (basePoint_mem_level_six hga)) i f hf).1 true _ hs), basePoint_apply,
      AlgHom.comp_apply, hπ2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf)]
    exact hf

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField
