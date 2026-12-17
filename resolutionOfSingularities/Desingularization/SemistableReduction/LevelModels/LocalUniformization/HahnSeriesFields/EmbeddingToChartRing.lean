import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.PullbackRingMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussTupleIntegrallyClosed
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

theorem embedding_mem_ring_of_mem_productChartRing (x : D.L₁) (hx : D.σ x ∈ productChartRing D.C D.d0) : D.σ x ∈ D.C.R := by
  obtain ⟨pg, ph, hh, he⟩ := exists_eq_evalAlgHom_div_of_mem_centerSubalgebra hx
  have hz : IsAlgebraic D.F (D.σ x) := isAlgebraic_algebraMap (⟨D.σ x, D.hσF x⟩ : D.F)
  have h0 : evalAlgHom D.C.R D.d0 ph ≠ 0 := ne_zero_of_norm_eq_one hh
  have hm : evalAlgHom D.C.R D.d0 pg = D.σ x * evalAlgHom D.C.R D.d0 ph := by
    rw [he, div_mul_cancel₀ _ h0]
  obtain ⟨α, hα⟩ := exists_norm_coeff_eq_one_of_norm_evalAlgHom_eq_one (fun i => (D.norm_targetParams_eq_one i).le) D.norm_le_one_of_mem_chart_ring ph hh
  have hc := coeff_eq_mul_coeff_of_evalAlgHom_eq_mul (fun f hf => D.mem_targetField_of_mem_chart_ring hf) D.hGd0 hz hm α
  have hα0 : ((ph.coeff α : D.C.R) : Ω) ≠ 0 := ne_zero_of_norm_eq_one hα
  have hs : D.σ x = ((pg.coeff α : D.C.R) : Ω) / ((ph.coeff α : D.C.R) : Ω) := by
    rw [hc, mul_div_cancel_right₀ _ hα0]
  rw [hs]
  exact div_mem_ring_of_norm_eq_one D.C (pg.coeff α).2 (ph.coeff α).2 hα

theorem embedding_mem_ring_of_coe_eq (x : D.L₁) (f : D.pullbackRing) (h : (f : Ω) = x) : D.σ x ∈ D.C.R := by
  have hm := D.pullbackRingHom_mem_productChartRing f
  rw [D.pullbackRingHom_eq_embedding x f h] at hm
  exact D.embedding_mem_ring_of_mem_productChartRing x hm

def embeddingToChartRing : D.pullbackRing →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] productChartRing D.C D.d0 := D.embeddingOnPullbackRing.codRestrict (productChartRing D.C D.d0) D.pullbackRingHom_mem_productChartRing

theorem bijective_embeddingToChartRing : Function.Bijective D.embeddingToChartRing := by
  constructor
  · intro f g h
    have h1 : D.extendedEmbedding ⟨f, D.pullbackRing_le_adjoinParams f.2⟩ = D.extendedEmbedding ⟨g, D.pullbackRing_le_adjoinParams g.2⟩ := congrArg Subtype.val h
    have h2 := congrArg Subtype.val (D.extendedEmbedding_injective h1)
    exact Subtype.ext h2
  · intro y
    obtain ⟨x, hx⟩ := D.exists_extendedEmbedding_eq_of_mem_productChartRing y.2
    refine ⟨⟨x, D.mem_pullbackRing_iff.2 ⟨x.2, by rw [hx]; exact y.2⟩⟩, Subtype.ext ?_⟩
    show D.extendedEmbedding ⟨x, _⟩ = y
    exact hx

theorem isIntegrallyClosed_pullbackRing (hN : ∀ f ∈ D.F, IsIntegral D.C.R f → f ∈ D.C.R) : IsIntegrallyClosed D.pullbackRing := by
  have := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings.isIntegrallyClosed_sup_adjoin_of_isGaussTuple D.C hN D.hGd0
  have : IsIntegrallyClosed (productChartRing D.C D.d0) := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings.centerSubalgebra_isIntegrallyClosed _
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective (D.embeddingToChartRing : D.pullbackRing →+* productChartRing D.C D.d0) D.bijective_embeddingToChartRing).symm

theorem exists_algHom_pullbackRing_near_embedding (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hCS : D.C.R ≤ S) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : ∀ f : S, ‖π f - f‖ < 1)
    (d' : Fin D.M → Ω) (hd' : ∀ i, ‖d' i - D.d0 i‖ < 1) :
    ∃ χ : D.pullbackRing →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ f, ‖χ f - D.embeddingOnPullbackRing f‖ < 1) ∧
      (∀ (x : D.L₁) (f : D.pullbackRing) (z : S), (f : Ω) = x → (z : Ω) = D.σ x → χ f = π z) ∧
      ∀ i (f : D.pullbackRing), (f : Ω) = D.d i → χ f = d' i := by
  let φ : D.C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := π.comp (Subalgebra.inclusion hCS)
  have hφ : ∀ f : D.C.R, ‖φ f - f‖ < 1 := fun f => hπ _
  obtain ⟨P, hP, hPc⟩ := exists_algHom_centerSubalgebra_close (fun f hf => D.mem_targetField_of_mem_chart_ring hf) D.norm_le_one_of_mem_chart_ring D.hGd0 hd' φ hφ
  refine ⟨P.comp D.embeddingToChartRing, fun f => hPc (D.embeddingToChartRing f), fun x f z hf hz => ?_, fun i f hf => ?_⟩
  · have hm := D.embedding_mem_ring_of_coe_eq x f hf
    have e1 : ((D.embeddingToChartRing f : productChartRing D.C D.d0) : Ω) = D.σ x := D.pullbackRingHom_eq_embedding x f hf
    have e2 : ((D.embeddingToChartRing f : productChartRing D.C D.d0) : Ω) = evalAlgHom D.C.R D.d0 (MvPolynomial.C (⟨D.σ x, hm⟩ : D.C.R)) / evalAlgHom D.C.R D.d0 1 := by
      rw [evalAlgHom_C, map_one, div_one]; exact e1
    rw [AlgHom.comp_apply, hP _ _ _ (by rw [map_one, norm_one]) e2, evalMovedHom_C, map_one, div_one]
    show π _ = π z
    congr 1
    exact Subtype.ext hz.symm
  · have e1 : ((D.embeddingToChartRing f : productChartRing D.C D.d0) : Ω) = evalAlgHom D.C.R D.d0 (MvPolynomial.X i) / evalAlgHom D.C.R D.d0 1 := by
      rw [evalAlgHom_X, map_one, div_one]; exact D.pullbackRingHom_eq_targetParams i f hf
    rw [AlgHom.comp_apply, hP _ _ _ (by rw [map_one, norm_one]) e1, evalMovedHom_X, map_one, div_one]

end ChartExtensionData
end
end ChartExtension
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
