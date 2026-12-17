import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.RestrictionOfNearPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtensionToCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtensionEmbedding
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.AgreementOnAffineModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.SecondChartNearPoint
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

theorem apply_eq_of_mem_secondChart_ring (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω)
    (π₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hπ₀ϑ : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      π₀ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X) f₀) = ϑ f)
    (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) (hf : (f : Ω) ∈ X.C₂.R) (e : (f : Ω) = f₂) :
    π₀ f₂ = ϑ f := by
  obtain ⟨b, hb, hbm, hfb⟩ := (X.h₂ true).le.1.2 _ hf
  have hbK : b ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hb
  let bL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨b, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.base_le_adjoinParams_gaussVar Z hbK⟩
  let fbL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := f * bL
  have h1 := hπ₀ϑ bL ⟨b, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₁ a hb⟩ hb rfl
  have h2 := hπ₀ϑ fbL ⟨(f : Ω) * b, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₁ a hfb⟩ hfb rfl
  have h3 : π₀ f₂ * π₀ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X) ⟨b, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₁ a hb⟩) =
      π₀ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X) ⟨(f : Ω) * b, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₁ a hfb⟩) := by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    show (f₂ : Ω) * b = (f : Ω) * b
    rw [e]
  rw [h1, h2, map_mul] at h3
  have hb0 : ϑ bL ≠ 0 := by
    intro h0
    have : bL = 0 := ϑ.toRingHom.injective (by rw [map_zero]; exact h0)
    exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.ne_zero_of_isMonomial X.C₂ hbm (congrArg Subtype.val this)
  exact mul_right_cancel₀ hb0 h3

theorem isRestrictionOfPoint_of_agree_on_affineModel (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω)
    (π₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) X.C₂.x π₀)
    (hπ₀ϑ : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      π₀ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X) f₀) = ϑ f)
    (hπ₀a : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a), (f : Ω) = a i → π₀ f = a i)
    (A₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hA₂K : A₂ ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) (hA₂ : (X.C₂.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) A₂)
    (T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (Γ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hΓ1 : ∀ t, ‖Γ t‖ ≤ 1)
    (hA₂T : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ A₂ → Z.Qb f ∈ T)
    (hΓA₂ : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T), (f : Ω) ∈ A₂ → ‖Γ ⟨_, hf⟩ - ϑ f‖ < 1)
    (hx : ∀ i, ∃ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T), (f : Ω) = X.C₂.x i ∧
      ‖Γ ⟨_, hf⟩ - ϑ f‖ < ‖ϑ f‖)
    (P₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hP₁le : ∀ f, ‖P₁ f‖ ≤ 1)
    (hA₁T : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ → Z.Qb f ∈ T)
    (hP₁ : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hf : Z.Qb f ∈ T) (f₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) ∈ Z.A₁ →
      (f : Ω) = f₀ → P₁ f₀ = Γ ⟨_, hf⟩)
    (hPa : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) = a i → ‖P₁ f - a i‖ < 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.IsRestrictionOfPoint X P₁ := by
  have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AffineModelAgreement.apply_eq_of_mem_secondChart_ring Z ϑ π₀ hπ₀ϑ
  obtain ⟨Λ, hΛc, hΛΓ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AffineModelAgreement.exists_secondChart_point_near Z ϑ π₀ hπ₀ h2 A₂ hA₂K hA₂ T Γ hΓ1 hA₂T hΓA₂
  have hΛle : ∀ f, ‖Λ f‖ ≤ 1 := fun f => by
    have e : Λ f = (Λ f - π₀ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a) f)) +
        π₀ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a) f) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hΛc f).le (hπ₀.1 _).1)
  have hΛx : ∀ i, ‖Λ ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩‖ = ‖X.C₂.x i‖ := by
    intro i
    obtain ⟨f, hf, hfx, hrel⟩ := hx i
    have hR : (f : Ω) ∈ X.C₂.R := hfx ▸ (X.C₂.x_mem i).1
    have e1 : (⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ : X.C₂.R) = ⟨f, hR⟩ := Subtype.ext hfx.symm
    rw [e1, hΛΓ f hf hR]
    have hn : ‖Γ ⟨_, hf⟩‖ = ‖ϑ f‖ := by
      have e : Γ ⟨_, hf⟩ = (Γ ⟨_, hf⟩ - ϑ f) + ϑ f := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrel.ne).trans (max_eq_right hrel.le)
    rw [hn, ← h2 f ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing X.C₂ a hR⟩ hR rfl]
    exact hπ₀.2 i _ hfx
  have haR : ∀ i, a i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := fun i =>
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  let v : Fin N → Ω := fun i => P₁ ⟨a i, haR i⟩
  have hv : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a), (f : Ω) = a i → ‖v i - π₀ f‖ < 1 := fun i f hf => by
    rw [hπ₀a i f hf]; exact hPa i _ rfl
  have hPa' : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) = a i → P₁ f = v i := fun i f hf => by
    show P₁ f = P₁ ⟨a i, haR i⟩
    congr 1; exact Subtype.ext hf
  have hP₁' : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R), P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩ := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AffineModelAgreement.apply_eq_of_agree_on_affineModel Z P₁ hP₁le Λ hΛle ?_
    intro f₀ hA hR
    have hK : (f₀ : Ω) ∈ K := (Z.hA₁.1.2.2 _).2 ⟨f₀, hA, 1, one_mem _, by simp⟩
    let fL : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨f₀, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SecondChartPoints.base_le_adjoinParams_gaussVar Z hK⟩
    rw [hP₁ fL (hA₁T fL hA) f₀ hA rfl]
    exact (hΛΓ fL (hA₁T fL hA) hR).symm
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.isRestrictionOfPoint_of_near X hG π₀ hπ₀ Λ hΛc hΛx v hv P₁ hP₁' hPa'

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AffineModelAgreement
