import Desingularization.LogResolution.FormalFlows.CompSymmFieldRange
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves Desingularization.LogResolution.AdditiveWords.EvaluationAlongAlgHom
namespace FieldRangeComposition
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def chartDataOfEmbeddings (Qb ϑ : L →ₐ[k] Ω) (H₀ : Set L)
    (B₀ : Subalgebra k Ω) (hB₀ : B₀ = Algebra.adjoin k ((fun f => Qb f) '' H₀))
    (hB1 : ∀ x ∈ B₀, ‖x‖ ≤ 1) (hle : ∀ y ∈ Algebra.adjoin k H₀, ‖ϑ y‖ ≤ 1)
    (hlt : ∀ y ∈ Algebra.adjoin k H₀, ‖Qb y‖ < 1 → ‖ϑ y‖ < 1)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange)
    (hC' : (C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' H₀)))
    {M : ℕ} (d d0 : Fin M → Ω) (hGd : IsGaussTuple (normValuation Ω) Qb.fieldRange.val d 1)
    (hGd0 : IsGaussTuple (normValuation Ω) ϑ.fieldRange.val d0 1) : ExtensionData k Ω where
  L₁ := Qb.fieldRange
  M := M
  d := d
  d0 := d0
  σ := compSymmFieldRange Qb ϑ
  F := ϑ.fieldRange
  C := C'
  B₀ := B₀
  hGd := hGd
  hGd0 := hGd0
  hσF := compSymmFieldRange_mem_fieldRange Qb ϑ
  hFσ := exists_compSymmFieldRange_eq Qb ϑ
  hB₀L := mem_fieldRange_of_mem_subalgebra Qb H₀ B₀ hB₀
  hB₀1 := hB1
  hσB := norm_compSymmFieldRange_le_one Qb ϑ H₀ B₀ hB₀ hle hlt
  hCB := compSymmFieldRange_mem_centerRing Qb ϑ H₀ B₀ hB₀ ϑ.fieldRange C' hC'
  hCR := exists_eq_div_compSymmFieldRange_of_mem_centerRing Qb ϑ H₀ B₀ hB₀ ϑ.fieldRange C' hC'

end
end FieldRangeComposition
end Desingularization.LogResolution.AdditiveWords
