import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.ChartElementsInAmbient
open Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.PositiveCharUniformization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

noncomputable def chartOfIsChart (hM : ChartCenterGeneratedByCoordinates k Ω w) (hS : ChartResidueSeparable k Ω w) (hA : ChartRingIsLocalizationOfFG k Ω w) (hI : ChartDimensionsEqInvariants k Ω w)
    (K : IntermediateField k Ω) (r s c : ℕ)
    (hr : IsRationalRank (w.comap (algebraMap k Ω)) (restrictValuation w K) r) (hs : IsResidueFieldTrdeg (w.comap (algebraMap k Ω)) (restrictValuation w K) s)
    (ht : HasTranscendenceBasisOfCard k K (r + s + c)) (π : groundValuationRing k w) (R : Subalgebra (groundValuationRing k w) K) (x : Fin (r + 1) → K) (y : Fin c → K)
    (W : Fin s → K) (h : IsEtaleSemistableChart (w.comap (algebraMap k Ω)) (restrictValuation w K) π R x y W) : ValuationChart w K where
  r := r
  c := c
  s := s
  π := (π : k)
  x0 := (x 0 : Ω)
  x i := (x i.succ : Ω)
  y j := (y j : Ω)
  W l := (W l : Ω)
  R := subalgebraToAmbient R
  aff := exists_isAffineModel_eq_localizationAtCenter hA h
  pi_ne := fun e => h.1 (Subtype.ext e)
  pi_lt := h.2.1
  prod_eq := prod_coe_semistableVar_eq_of_isEtaleSemistableChart h
  x0_mem := ⟨mem_subalgebraToAmbient.2 (semistableVar_mem h 0), h.2.2.2.2.1 0⟩
  x_mem i := ⟨mem_subalgebraToAmbient.2 (semistableVar_mem h i.succ), h.2.2.2.2.1 i.succ⟩
  y_mem j := ⟨mem_subalgebraToAmbient.2 (smallVar_mem h j), h.2.2.2.2.2.1 j⟩
  W_mem l := mem_subalgebraToAmbient.2 (residueVar_mem h l)
  max_eq := exists_combination_coe_of_lt_one hM h
  valIndep := valuesMulIndependent_coe_semistableVar h
  resIndep := residuesAlgebraicIndependent_coe_residueVar h
  res_sep := exists_separable_polynomial_coe_of_isEtaleSemistableChart hS h
  r_eq := (hI K r s c hr hs ht).1
  s_eq := (hI K r s c hr hs ht).2.1
  dim_eq := (hI K r s c hr hs ht).2.2

theorem chartLiftsToAmbient_of_centerGenerated_residueSeparable (hM : ChartCenterGeneratedByCoordinates k Ω w) (hS : ChartResidueSeparable k Ω w) (hA : ChartRingIsLocalizationOfFG k Ω w) (hI : ChartDimensionsEqInvariants k Ω w) : ChartLiftsToAmbient k Ω w := by
  intro K _ r s c hr hs ht π R x y W h
  refine ⟨chartOfIsChart hM hS hA hI K r s c hr hs ht π R x y W h, fun f => mem_subalgebraToAmbient.symm, fun ψ hψ => exists_coe_eq_unit_mul_prod_of_isMonomial h ψ hψ,
    fun ψ hψ => exists_coe_eq_algebraMap_mul_of_isPseudouniformizerMultiple ψ hψ⟩

end Desingularization.SemistableReduction.LevelSubrings
