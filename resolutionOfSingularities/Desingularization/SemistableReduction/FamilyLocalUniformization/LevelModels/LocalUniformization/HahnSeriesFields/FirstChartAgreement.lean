import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.ChartRingInProductChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

variable {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω}

theorem apply_chartRingHom_eq_of_comp_inclusion_eq (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ContainsPushedGenerators Y A) (χ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (Q : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hχQ : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f' : A) (hf : (f : Ω) ∈ X.C₁.R), (f' : Ω) = Z.Qb f →
      χ f' = Q ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hf⟩)
    (π₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) X.C₂.x π₂)
    (hπ₂P : π₂.comp (Subalgebra.inclusion Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart) = Q) :
    ∀ r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂, χ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chartRingHom hA r) = π₂ ⟨((r : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X r.2⟩ := by
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.eq_isCentredPoint_of_eq_on_firstChart π₂ hπ₂ ((χ : A →+* Ω).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chartRingHom hA)) (fun r hr => ?_)
  show χ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chartRingHom hA r) = _
  rw [hχQ ⟨((r : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ r.2⟩ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chartRingHom hA r) hr (by rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_eq_extensionEmbedding Z r]; rfl), ← hπ₂P, AlgHom.comp_apply]
  congr 1

theorem apply_scaledShiftVar_eq_mul_shiftedParameter (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ContainsPushedGenerators Y A) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (χ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (huA : Y.u ∈ A) (U : Ω) (hU : U ≠ 0)
    (hχu : χ ⟨Y.u, huA⟩ = U) (hχc : ∀ i, χ ⟨Y.c i, hA.c i⟩ = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i * U)
    (π₂ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (h1 : ∀ r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂, χ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chartRingHom hA r) = π₂ ⟨((r : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X r.2⟩) (i : Fin X.e) :
    χ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.scaledShiftVar hA i) = π₂ ⟨((X.ν₂ : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X X.ν₂.2⟩ * Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i := by
  have hu0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.radiusVar_ne_zero Y
  have e : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.scaledShiftVar hA i * ⟨Y.u, huA⟩ = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chartRingHom hA X.ν₂ * ⟨Y.c i, hA.c i⟩ := by
    apply Subtype.ext
    show Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u * Y.c i * Y.u = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * Y.c i
    field_simp
  have e2 := congrArg χ e
  rw [map_mul, map_mul, hχu, hχc, h1 X.ν₂] at e2
  apply mul_right_cancel₀ hU
  rw [e2]; ring

theorem eq_on_firstChart_ring_of_eq_on_affineModel (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (Q : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (π' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hgen : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) (f₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a), (f : Ω) ∈ Z.A₁ → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → Q f₀ = π' f₁) :
    ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) (f₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a), (f : Ω) ∈ X.C₁.R → (f : Ω) = f₀ →
      (f₁ : Ω) = Z.Qb f → Q f₀ = π' f₁ := by
  intro f f₀ f₁ hf h0 h1
  have hfc : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
  obtain ⟨g, hg, h, hh, wh, hfe⟩ := hfc
  have hh0 : h ≠ 0 := by rintro rfl; simp at wh
  have hgK : g ∈ K := Z.hA₁.1.le_restrictScalars hg
  have hhK : h ∈ K := Z.hA₁.1.le_restrictScalars hh
  let gF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z hgK⟩
  let hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨h, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z hhK⟩
  have hgC : g ∈ X.C₁.R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.mem_firstChart_ring_of_mem_affineModel Z hg
  have hhC : h ∈ X.C₁.R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.mem_firstChart_ring_of_mem_affineModel Z hh
  have hgR : Z.Qb gF ∈ Z.R₁.R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X hgC))
  have hhR : Z.Qb hF ∈ Z.R₁.R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X hhC))
  let g₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hgC⟩
  let h₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a := ⟨h, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hhC⟩
  let g₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := ⟨Z.Qb gF, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z hgR⟩
  let h₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := ⟨Z.Qb hF, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z hhR⟩
  have eg : Q g₀ = π' g₁ := hgen gF g₀ g₁ hg rfl rfl
  have eh : Q h₀ = π' h₁ := hgen hF h₀ h₁ hh rfl rfl
  have hfh : f * hF = gF := Subtype.ext (by
    show (f : Ω) * h = g
    rw [hfe, div_mul_cancel₀ _ hh0])
  have r0 : f₀ * h₀ = g₀ := Subtype.ext (by
    show (f₀ : Ω) * h = g
    rw [← h0, hfe, div_mul_cancel₀ _ hh0])
  have r1 : f₁ * h₁ = g₁ := Subtype.ext (by
    show (f₁ : Ω) * Z.Qb hF = Z.Qb gF
    rw [h1, ← map_mul, hfh])
  have hiC : h⁻¹ ∈ X.C₁.R := by
    have : h⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.A₁ := ⟨1, one_mem _, h, hh, wh, by rw [one_div]⟩
    rw [← Z.hA₁.2] at this; exact this
  have hu : h₀ * ⟨h⁻¹, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hiC⟩ = 1 := Subtype.ext (by
    show h * h⁻¹ = 1
    exact mul_inv_cancel₀ hh0)
  have hQh : Q h₀ ≠ 0 := by
    intro e
    have := congrArg Q hu
    rw [map_mul, e, zero_mul, map_one] at this
    exact zero_ne_one this
  have q0 := congrArg Q r0
  have q1 := congrArg π' r1
  rw [map_mul] at q0 q1
  apply mul_right_cancel₀ hQh
  rw [q0, eg, ← q1, eh]

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
