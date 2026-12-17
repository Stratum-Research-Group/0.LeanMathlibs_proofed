import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FormalFlows.FieldRangeEquiv
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ChartExtension
namespace FieldRangeTransport
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def chartDataOfEmbeddingPair (Qb ϑ : L →ₐ[k] Ω) (H₀ H : Finset L)
    (B₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hB₀ : B₀ = Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Qb f) '' (H₀ : Set L)))
    (hB1 : ∀ x ∈ B₀, ‖x‖ ≤ 1) (hH0 : H₀ ⊆ H) (hH : ∀ h ∈ H, ‖ϑ h‖ = ‖Qb h‖)
    (hlt : ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set L), ‖Qb y‖ < 1 → ‖ϑ y‖ < 1)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange)
    (hC' : (C'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set L))))
    {M : ℕ} (d d0 : Fin M → Ω) (hGd : IsGaussTuple (normValuation Ω) Qb.fieldRange.val d 1)
    (hGd0 : IsGaussTuple (normValuation Ω) ϑ.fieldRange.val d0 1) : ChartExtensionData k Ω where
  L₁ := Qb.fieldRange
  M := M
  d := d
  d0 := d0
  σ := compFieldRangeSymm Qb ϑ
  F := ϑ.fieldRange
  C := C'
  B₀ := B₀
  hGd := hGd
  hGd0 := hGd0
  hσF := compFieldRangeSymm_mem_fieldRange Qb ϑ
  hFσ := exists_compFieldRangeSymm_eq Qb ϑ
  hB₀L := mem_fieldRange_of_mem Qb H₀ B₀ hB₀
  hB₀1 := hB1
  hσB := norm_compFieldRangeSymm_le_one_of_mem Qb ϑ H₀ H B₀ hB₀ hB1 hH0 hH hlt
  hCB := compFieldRangeSymm_mem_ring_of_mem Qb ϑ H₀ B₀ hB₀ ϑ.fieldRange C' hC'
  hCR := exists_eq_div_compFieldRangeSymm_of_mem_ring Qb ϑ H₀ B₀ hB₀ ϑ.fieldRange C' hC'

end
end FieldRangeTransport
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
