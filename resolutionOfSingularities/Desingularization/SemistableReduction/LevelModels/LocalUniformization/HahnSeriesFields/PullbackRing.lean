import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ChartExtensionData
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace ChartExtensionData
variable (D : ChartExtensionData k Ω)

def pullbackRing : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω :=
  ((productChartRing D.C D.d0).comap (D.extendedEmbedding.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map ((adjoinParams D.L₁ D.d).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))

theorem mem_pullbackRing_iff {x : Ω} : x ∈ D.pullbackRing ↔ ∃ h : x ∈ adjoinParams D.L₁ D.d, D.extendedEmbedding ⟨x, h⟩ ∈ productChartRing D.C D.d0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨⟨x, h⟩, hy, rfl⟩

theorem pullbackRing_le_adjoinParams : D.pullbackRing ≤ (adjoinParams D.L₁ D.d).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :=
  fun _ hx => (D.mem_pullbackRing_iff.1 hx).1

def embeddingOnPullbackRing : D.pullbackRing →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := (D.extendedEmbedding.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (Subalgebra.inclusion D.pullbackRing_le_adjoinParams)

theorem pullbackRingHom_apply (f : D.pullbackRing) : D.embeddingOnPullbackRing f = D.extendedEmbedding ⟨f, D.pullbackRing_le_adjoinParams f.2⟩ := rfl

theorem pullbackRingHom_mem_productChartRing (f : D.pullbackRing) : D.embeddingOnPullbackRing f ∈ productChartRing D.C D.d0 := (D.mem_pullbackRing_iff.1 f.2).2

theorem mem_targetField_of_mem_chart_ring {y : Ω} (hy : y ∈ D.C.R) : y ∈ D.F := MonomialElements.mem_of_mem_chart_ring D.C hy

theorem norm_le_one_of_mem_chart_ring : ∀ y ∈ D.C.R, ‖y‖ ≤ 1 := norm_le_one_of_mem_valuationChart_ring D.C

theorem exists_extendedEmbedding_eq_of_mem_productChartRing {y : Ω} (hy : y ∈ productChartRing D.C D.d0) : ∃ x, D.extendedEmbedding x = y := by
  have hle : D.C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range D.d0) ≤
      D.extendedEmbedding.fieldRange.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := by
    refine sup_le (fun z hz => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨x, hx⟩ := D.hFσ z (D.mem_targetField_of_mem_chart_ring hz)
      exact AlgHom.mem_fieldRange.2 ⟨IntermediateField.inclusion le_sup_left x, by rw [← hx]; exact D.extendedEmbedding_eq_embedding x _ rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact AlgHom.mem_fieldRange.2 ⟨⟨D.d i, PushedEmbedding.mem_adjoinParams D.L₁ D.d i⟩, D.extendedEmbedding_eq_targetParams i _ rfl⟩
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hy
  exact AlgHom.mem_fieldRange.1 (div_mem (hle hg) (hle hh))

theorem norm_evalMovedHom_lt_one_of_norm_evalAlgHom_lt_one (q : MvPolynomial (Fin D.M) D.B₀) (h : ‖evalAlgHom D.B₀ D.d q‖ < 1) : ‖evalMovedHom D.embeddingOnBaseRing D.d0 q‖ < 1 :=
  norm_evalMovedHom_lt_one (fun i => (D.norm_targetParams_eq_one i).le) D.embeddingOnBaseRing q fun α =>
    (D.hσB ⟨_, D.hB₀L _ (q.coeff α).2⟩ (q.coeff α).2).2 (lt_of_le_of_lt (norm_coeff_le_norm_evalAlgHom D.hB₀L D.hGd q α) h)

theorem norm_evalMovedHom_le_one (q : MvPolynomial (Fin D.M) D.B₀) : ‖evalMovedHom D.embeddingOnBaseRing D.d0 q‖ ≤ 1 :=
  Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ChartExtension.norm_evalMovedHom_le_one (fun i => (D.norm_targetParams_eq_one i).le) D.embeddingOnBaseRing q fun α => (D.hσB ⟨_, D.hB₀L _ (q.coeff α).2⟩ (q.coeff α).2).1

theorem norm_evalAlgHom_eq_one_of_norm_evalMovedHom_eq_one (q : MvPolynomial (Fin D.M) D.B₀) (h : ‖evalMovedHom D.embeddingOnBaseRing D.d0 q‖ = 1) : ‖evalAlgHom D.B₀ D.d q‖ = 1 :=
  le_antisymm (norm_evalAlgHom_le_one D.norm_params_eq_one D.hB₀1 q) (not_lt.1 fun hl => by
    have := D.norm_evalMovedHom_lt_one_of_norm_evalAlgHom_lt_one q hl
    rw [h] at this
    exact lt_irrefl _ this)

theorem ne_zero_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : z ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem exists_div_repr_of_extendedEmbedding_mem (x : adjoinParams D.L₁ D.d) (hx : D.extendedEmbedding x ∈ productChartRing D.C D.d0) : ∃ p q : MvPolynomial (Fin D.M) D.B₀,
    ‖evalMovedHom D.embeddingOnBaseRing D.d0 q‖ = 1 ∧ (x : Ω) = evalAlgHom D.B₀ D.d p / evalAlgHom D.B₀ D.d q ∧
      D.extendedEmbedding x = evalMovedHom D.embeddingOnBaseRing D.d0 p / evalMovedHom D.embeddingOnBaseRing D.d0 q := by
  obtain ⟨pg, ph, hh, he⟩ := exists_eq_evalAlgHom_div_of_mem_centerSubalgebra hx
  have hc : ∀ (pp : MvPolynomial (Fin D.M) D.C.R) α, ∃ g h : D.B₀, ‖D.embeddingOnBaseRing h‖ = 1 ∧
      ((pp.coeff α : D.C.R) : Ω) = D.embeddingOnBaseRing g / D.embeddingOnBaseRing h := by
    intro pp α
    obtain ⟨g, h, hg, hh, h1, e⟩ := D.hCR _ (pp.coeff α).2
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩, h1, e⟩
  obtain ⟨e1, p, he1, hp⟩ := exists_evalMovedHom_eq_mul_evalAlgHom D.d0 D.embeddingOnBaseRing pg (hc pg)
  obtain ⟨e2, q, he2, hq⟩ := exists_evalMovedHom_eq_mul_evalAlgHom D.d0 D.embeddingOnBaseRing ph (hc ph)
  have hq' : evalMovedHom D.embeddingOnBaseRing D.d0 (q * MvPolynomial.C e1) = D.embeddingOnBaseRing e2 * evalAlgHom D.C.R D.d0 ph * D.embeddingOnBaseRing e1 := by
    rw [map_mul, hq, evalMovedHom_C]
  have hp' : evalMovedHom D.embeddingOnBaseRing D.d0 (p * MvPolynomial.C e2) = D.embeddingOnBaseRing e1 * evalAlgHom D.C.R D.d0 pg * D.embeddingOnBaseRing e2 := by
    rw [map_mul, hp, evalMovedHom_C]
  have hn : ‖evalMovedHom D.embeddingOnBaseRing D.d0 (q * MvPolynomial.C e1)‖ = 1 := by
    rw [hq', norm_mul, norm_mul, he1, he2, hh]
    simp
  have hΨ : D.extendedEmbedding x = evalMovedHom D.embeddingOnBaseRing D.d0 (p * MvPolynomial.C e2) / evalMovedHom D.embeddingOnBaseRing D.d0 (q * MvPolynomial.C e1) := by
    rw [hp', hq', he]
    have := ne_zero_of_norm_eq_one he1
    have := ne_zero_of_norm_eq_one he2
    have := ne_zero_of_norm_eq_one hh
    field_simp
  refine ⟨p * MvPolynomial.C e2, q * MvPolynomial.C e1, hn, ?_, hΨ⟩
  have hA : D.extendedEmbedding (x * D.evalParams (q * MvPolynomial.C e1)) = D.extendedEmbedding (D.evalParams (p * MvPolynomial.C e2)) := by
    rw [map_mul, extendedEmbedding_evalParams, extendedEmbedding_evalParams, hΨ, div_mul_cancel₀ _ (ne_zero_of_norm_eq_one hn)]
  have hA' := congrArg (fun z : adjoinParams D.L₁ D.d => (z : Ω)) (D.extendedEmbedding_injective hA)
  simp only [MulMemClass.coe_mul, coe_evalParams] at hA'
  have h0 : evalAlgHom D.B₀ D.d (q * MvPolynomial.C e1) ≠ 0 := ne_zero_of_norm_eq_one (D.norm_evalAlgHom_eq_one_of_norm_evalMovedHom_eq_one _ hn)
  rw [eq_div_iff h0]
  exact hA'

end ChartExtensionData
end
end ChartExtension
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
