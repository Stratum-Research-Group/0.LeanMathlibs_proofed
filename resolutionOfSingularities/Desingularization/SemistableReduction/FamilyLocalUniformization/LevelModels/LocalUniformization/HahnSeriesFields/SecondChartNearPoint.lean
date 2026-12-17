import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.RestrictionOfNearPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtensionToCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AffineModelAgreement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem exists_secondChart_point_near (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω)
    (π₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) X.C₂.x π₀)
    (hπ₀ϑ2 : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a), (f : Ω) ∈ X.C₂.R → (f : Ω) = f₂ → π₀ f₂ = ϑ f)
    (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hA₂K : A₂ ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) (hA₂ : (X.C₂.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂)
    (T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (Γ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hA₂T : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ A₂ → Z.Qb f ∈ T)
    (hΓA₂ : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T), (f : Ω) ∈ A₂ → ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1) :
    ∃ Λ : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, (∀ f : X.C₂.R, ‖Λ f - π₀ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a) f)‖ < 1) ∧
      ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T) (hR : (f : Ω) ∈ X.C₂.R), Λ ⟨f, hR⟩ = Γ ⟨_, hf⟩ := by
  have hKL : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := le_sup_left.trans le_sup_left
  have hAL : A₂ ≤ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) :=
    fun f hf => hKL (hA₂K hf)
  let q : A₂ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω :=
    (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion hAL)
  have hq : ∀ f : A₂, q f ∈ T := fun f => hA₂T ⟨f, hAL f.2⟩ f.2
  let φ : A₂ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := Γ.comp (q.codRestrict T hq)
  have hφ : ∀ f : A₂, φ f = Γ ⟨Z.Qb ⟨f, hAL f.2⟩, hA₂T ⟨f, hAL f.2⟩ f.2⟩ := fun f => rfl
  have hRc : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂ ≤ X.C₂.R := fun f hf => by
    show f ∈ (X.C₂.R : Set Ω)
    rw [hA₂]
    exact hf
  have hcR : X.C₂.R ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂ := fun f hf => by
    have h' : f ∈ (X.C₂.R : Set Ω) := hf
    rw [hA₂] at h'
    exact h'
  have hAR : ∀ f ∈ A₂, f ∈ X.C₂.R := fun f hf => hRc ⟨f, hf, 1, one_mem _, by simp, by simp⟩
  let π₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω :=
    π₀.comp (Subalgebra.inclusion (hRc.trans (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a)))
  have hπ₁ : ∀ f, ‖π₁ f‖ ≤ 1 := fun f => (hπ₀.1 _).1
  have hφπ : ∀ f : A₂, ‖φ f - π₁ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients.le_centerSubalgebra A₂) f)‖ < 1 := by
    intro f
    rw [hφ f]
    have e : π₁ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients.le_centerSubalgebra A₂) f) = ϑ ⟨f, hAL f.2⟩ :=
      hπ₀ϑ2 ⟨f, hAL f.2⟩ _ (hAR f f.2) rfl
    rw [e]
    exact hΓA₂ ⟨f, hAL f.2⟩ _ f.2
  obtain ⟨φ', hφ'1, hφ'2⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_extension_to_centerSubalgebra π₁ hπ₁ φ hφπ
  refine ⟨φ'.comp (Subalgebra.inclusion hcR), fun f => ?_, fun f hf hR => ?_⟩
  · exact hφ'2 _
  · obtain ⟨g, h, h1, e⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_eq_div_of_mem_centerSubalgebra (hcR hR)
    have hn : ‖φ h‖ = 1 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.norm_apply_eq_one_of_norm_sub_lt_one π₁ hπ₁ φ hφπ h1
    have h0 : φ h ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ne_zero_of_norm_eq_one hn
    have hh0 : (h : Ω) ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ne_zero_of_norm_eq_one h1
    have e1 : (φ'.comp (Subalgebra.inclusion hcR)) ⟨f, hR⟩ * φ h = φ g := by
      rw [← hφ'1 h, ← hφ'1 g, AlgHom.comp_apply, ← map_mul]
      congr 1
      apply Subtype.ext
      show (f : Ω) * (h : Ω) = (g : Ω)
      rw [e, div_mul_cancel₀ _ hh0]
    have e2 : Γ ⟨_, hf⟩ * φ h = φ g := by
      rw [hφ h, hφ g, ← map_mul]
      congr 1
      apply Subtype.ext
      show Z.Qb f * Z.Qb ⟨h, hAL h.2⟩ = Z.Qb ⟨g, hAL g.2⟩
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      show (f : Ω) * (h : Ω) = (g : Ω)
      rw [e, div_mul_cancel₀ _ hh0]
    exact mul_right_cancel₀ h0 (e1.trans e2.symm)

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AffineModelAgreement
