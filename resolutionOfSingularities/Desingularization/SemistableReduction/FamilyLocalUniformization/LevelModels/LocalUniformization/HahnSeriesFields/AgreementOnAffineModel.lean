import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.RestrictionOfNearPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtensionToCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AffineModelAgreement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem apply_eq_of_agree_on_affineModel (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hP₁le : ∀ f, ‖P₁ f‖ ≤ 1)
    (Λ : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hΛle : ∀ f, ‖Λ f‖ ≤ 1)
    (hA : ∀ (f₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) (_ : (f₀ : Ω) ∈ Z.A₁) (hR : (f₀ : Ω) ∈ X.C₂.R), P₁ f₀ = Λ ⟨f₀, hR⟩)
    (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R) : P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩ := by
  have hC : ∀ x : Ω, x ∈ X.C₁.R ↔ x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.A₁ := fun x => by
    rw [← Z.hA₁.2]; rfl
  obtain ⟨g, hg, h, hh, h1, e⟩ := (hC _).1 hf
  have hgC : g ∈ X.C₁.R := (hC _).2 ⟨g, hg, 1, one_mem _, map_one _, by simp⟩
  have hhC : h ∈ X.C₁.R := (hC _).2 ⟨h, hh, 1, one_mem _, map_one _, by simp⟩
  have hiC : h⁻¹ ∈ X.C₁.R := (hC _).2 ⟨1, one_mem _, h, hh, h1, by simp⟩
  have h0 : h ≠ 0 := fun e0 => by rw [e0, map_zero] at h1; exact zero_ne_one h1
  have R1 : X.C₁.R ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₁ a
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  let gR : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := ⟨g, R1 hgC⟩
  let hR : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := ⟨h, R1 hhC⟩
  let iR : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := ⟨h⁻¹, R1 hiC⟩
  have hmul : f * hR = gR := Subtype.ext (by
    show (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have hinv : hR * iR = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  let f2 : X.C₂.R := ⟨f, h12 hf⟩
  let g2 : X.C₂.R := ⟨g, h12 hgC⟩
  let h2 : X.C₂.R := ⟨h, h12 hhC⟩
  have hmul2 : f2 * h2 = g2 := Subtype.ext (by
    show (f : Ω) * h = g
    rw [e, div_mul_cancel₀ _ h0])
  have hPg : P₁ gR = Λ g2 := hA gR hg (h12 hgC)
  have hPh : P₁ hR = Λ h2 := hA hR hh (h12 hhC)
  have hPh0 : P₁ hR ≠ 0 := fun e0 => by
    have := congrArg P₁ hinv
    rw [map_mul, map_one, e0, zero_mul] at this
    exact zero_ne_one this
  have e1 : P₁ f * P₁ hR = P₁ gR := by rw [← map_mul, hmul]
  have e2 : Λ f2 * Λ h2 = Λ g2 := by rw [← map_mul, hmul2]
  rw [hPg, hPh] at e1
  rw [hPh] at hPh0
  exact mul_right_cancel₀ hPh0 (e1.trans e2.symm)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AffineModelAgreement
