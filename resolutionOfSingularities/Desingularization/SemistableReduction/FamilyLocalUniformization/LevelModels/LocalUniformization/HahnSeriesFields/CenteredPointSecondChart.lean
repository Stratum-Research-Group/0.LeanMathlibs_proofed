import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LocalHenselization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.LetterVarNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall
namespace SecondChartPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1}

theorem centredPoint_secondChart_eq_point (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hC2S : X.C₂.R ≤ S) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (Q1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hP1 : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) (z : S), (f : Ω) = z → Q1 f = π z)
    (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) (π₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) X.C₂.x π₂)
    (hcomp : π₂.comp (Subalgebra.inclusion h) = Q1) (r : X.C₂.R) :
    π₂ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a) r) = π (Subalgebra.inclusion hC2S r) := by
  obtain ⟨b, hb, hbm, hrb⟩ := (X.h₂ true).le.1.2 r r.2
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  let bR : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := ⟨b, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₁ a hb⟩
  let rbR : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := ⟨r * b, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₁ a hrb⟩
  have hQ : ∀ x : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a, π₂ (Subalgebra.inclusion h x) = Q1 x := fun x => by
    rw [← hcomp]; rfl
  have e1 : Subalgebra.inclusion h rbR =
      Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a) r * Subalgebra.inclusion h bR := Subtype.ext rfl
  have hbS : b ∈ S := hC2S (h12 hb)
  have e2 : (⟨r * b, hC2S (h12 hrb)⟩ : S) = Subalgebra.inclusion hC2S r * ⟨b, hbS⟩ := Subtype.ext rfl
  have k1 : π₂ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a) r) * Q1 bR = π (Subalgebra.inclusion hC2S r) * Q1 bR := by
    rw [← hQ bR, ← map_mul, ← e1, hQ, hP1 rbR ⟨r * b, hC2S (h12 hrb)⟩ rfl, e2, map_mul, hQ bR, hP1 bR ⟨b, hbS⟩ rfl]
  have hb0 : Q1 bR ≠ 0 := by
    rw [← hQ bR]
    have hn := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_map_eq_of_isMonomial (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a) π₂ hπ₂ (Subalgebra.inclusion h bR) hbm
    intro h0
    rw [h0, norm_zero] at hn
    exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.ne_zero_of_isMonomial X.C₂ hbm (norm_eq_zero.1 hn.symm)
  exact mul_right_cancel₀ hb0 k1

end SecondChartPoints
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
