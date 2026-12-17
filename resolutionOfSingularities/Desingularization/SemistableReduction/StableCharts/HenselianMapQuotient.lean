import Desingularization.SemistableReduction.StableCharts.CoefficientDescent
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem isHenselianMap_comp_splitVariablesHom (R : Subring K) {M M' : ℕ} (μ : R) (q : ℕ)
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :
    IsHenselianMap (F := F) ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M).map (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)))
      (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R (M + M'))
      ((algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)).comp C) C
      (fun χ => χ.comp ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariablesHom)) := by
  refine isHenselianMap_precomp_ringHom _ (fun p hp => ?_)
    (fun c => ⟨c, by simp only [splitVariablesHom, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl⟩)
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R (M + M') ≤ ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M).map (algebraMap (MvPolynomial (Fin M) R)
      (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo))).comap
      ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariablesHom) := Ideal.span_le.2 (by
    rintro _ ⟨r, hr, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have key : ((Ideal.Quotient.mk (relationIdeal μ q Lo)).comp splitVariablesHom) (C r) =
        algebraMap (MvPolynomial (Fin M) R)
          (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo) (C r) := by
      simp only [splitVariablesHom, RingHom.comp_apply, coe_eval₂Hom, eval₂_C]; rfl
    rw [key]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨r, hr, rfl⟩))
  exact hle hp

theorem isHenselianMap_comp_algebraMap_quotient (R : Subring K) {M M' : ℕ} (μ : R) (q : ℕ)
    (Lo : Fin M' → MvPolynomial (Fin M') (MvPolynomial (Fin M) R)) :
    IsHenselianMap (F := F) ((Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M).map (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)))
      (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R M)
      ((algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo)).comp C) C
      (fun χ => χ.comp (algebraMap (MvPolynomial (Fin M) R) (MvPolynomial (Fin M') (MvPolynomial (Fin M) R) ⧸ relationIdeal μ q Lo))) :=
  isHenselianMap_precomp_ringHom _ (fun p hp => Ideal.mem_map_of_mem _ hp) (fun c => ⟨c, rfl⟩)

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
