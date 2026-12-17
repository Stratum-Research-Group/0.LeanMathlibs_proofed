import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DescendedCoefficients
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem isHenselianMap_quotient_splitVariables (R : Subring K) {M M' : ℕ} (μ : R) (q : ℕ)
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :
    IsHenselianMap (F := F) ((extendedMaximalIdeal v R M).map (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)))
      (extendedMaximalIdeal v R (M + M'))
      ((algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)).comp C) C
      (fun χ => χ.comp ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables)) := by
  refine isHenselianMap_comp_ringHom _ (fun p hp => ?_) (fun c => ⟨c, by simp only [splitVariables, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl⟩)
  have key : extendedMaximalIdeal v R (M + M') ≤ ((extendedMaximalIdeal v R M).map (algebraMap (MvPolynomial (Fin M) R)
      (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo))).comap
      ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables) := Ideal.span_le.2 (by
    rintro _ ⟨r, hr, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have h : ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariables) (C r) =
        algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) (C r) := by
      simp only [splitVariables, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl
    rw [h]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨r, hr, rfl⟩))
  exact key hp

theorem isHenselianMap_quotient_algebraMap (R : Subring K) {M M' : ℕ} (μ : R) (q : ℕ)
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :
    IsHenselianMap (F := F) ((extendedMaximalIdeal v R M).map (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)))
      (extendedMaximalIdeal v R M)
      ((algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)).comp C) C
      (fun χ => χ.comp (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo))) :=
  isHenselianMap_comp_ringHom _ (fun p hp => Ideal.mem_map_of_mem _ hp) (fun c => ⟨c, rfl⟩)

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
