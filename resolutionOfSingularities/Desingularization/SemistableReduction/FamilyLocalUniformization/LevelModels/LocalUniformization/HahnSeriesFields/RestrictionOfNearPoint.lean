import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.NearPointExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.NearPointExtension
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1}

theorem productChartRing_apply_ne_zero_of_norm_eq_one {L : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) (φ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a)
    (hf : ‖(f : Ω)‖ = 1) : φ f ≠ 0 :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.NearPointExtension.centerSubalgebra_apply_ne_zero_of_norm_eq_one _ φ f hf

theorem isCentredPoint_of_near (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (π₀ π' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a) C.x π₀)
    (Λ : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hR : ∀ f : C.R, π' (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing C a) f) = Λ f)
    (hΛx : ∀ i, ‖Λ ⟨C.x i, (C.x_mem i).1⟩‖ = ‖C.x i‖) (hc : ∀ f, ‖π' f - π₀ f‖ < 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a) C.x π' := by
  refine ⟨fun f => ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_le_one_of_norm_sub_lt_one (hπ₀.1 f).1 (hc f), fun hf => ?_⟩, fun i f hf => ?_⟩
  · have h0 := (hπ₀.1 f).2 hf
    have e : π' f = (π' f - π₀ f) + π₀ f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hc f) h0)
  · have e : f = Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing C a) ⟨C.x i, (C.x_mem i).1⟩ :=
      Subtype.ext hf
    rw [e, hR]
    exact hΛx i

theorem comp_inclusion_eq_of_agree (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (π' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (Λ : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (v : Fin N → Ω)
    (hR : ∀ f : X.C₂.R, π' (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a) f) = Λ f)
    (ha : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a), (f : Ω) = a i → π' f = v i) (P₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hP₁ : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R), P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩)
    (hPa : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) = a i → P₁ f = v i) :
    π'.comp (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X)) = P₁ := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  refine (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_algHom_ext X.C₁ P₁ (π'.comp (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X))) (fun f hf => ?_)
    (fun i f hf => ?_) (fun f hf => ?_)).symm
  · rw [AlgHom.comp_apply]
    have e : Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X) f =
        Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨f, h12 hf⟩ := Subtype.ext rfl
    rw [e, hR, hP₁ f hf]
  · have hf' : ((Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X) f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) : Ω) = a i := by
      rw [Subalgebra.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, hPa i f hf, ha i _ hf']
  · have hf' : ‖((Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X) f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) : Ω)‖ = 1 := by
      rw [Subalgebra.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.NearPointExtension.productChartRing_apply_ne_zero_of_norm_eq_one X.C₂ π' _ hf'

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.NearPointExtension

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1}

theorem isRestrictionOfPoint_of_near (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (π₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hπ₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) X.C₂.x π₀) (Λ : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hΛ : ∀ f : X.C₂.R, ‖Λ f - π₀ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a) f)‖ < 1)
    (hΛx : ∀ i, ‖Λ ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩‖ = ‖X.C₂.x i‖) (v : Fin N → Ω)
    (hv : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a), (f : Ω) = a i → ‖v i - π₀ f‖ < 1) (P₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hP₁ : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R), P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩)
    (hPa : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) = a i → P₁ f = v i) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.IsRestrictionOfPoint X P₁ := by
  obtain ⟨π', hR, ha, hc⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.NearPointExtension.exists_point_extending_near X.C₂ hG π₀ (fun f => (hπ₀.1 f).1) Λ hΛ v hv
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X, π', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.NearPointExtension.isCentredPoint_of_near X.C₂ π₀ π' hπ₀ Λ hR hΛx hc,
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.NearPointExtension.comp_inclusion_eq_of_agree X π' Λ v hR ha P₁ hP₁ hPa⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
