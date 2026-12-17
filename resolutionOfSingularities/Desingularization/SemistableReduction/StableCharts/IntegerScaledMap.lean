import Desingularization.SemistableReduction.StableCharts.LetterChainInvariance
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

noncomputable def mapToIntegerScaled {R : Subring K} (hR : R ≤ v.integer) {m : ℕ} (μ : v.integer) :
    MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) v.integer :=
  ((Desingularization.HenselianFunctions.scaleVars μ : MvPolynomial (Fin m) v.integer →ₐ[v.integer] _).toRingHom).comp
    (MvPolynomial.map (Subring.inclusion hR))

omit [CompleteSpace F] [IsAlgClosed F] in
theorem evalPoint_comp_mapToIntegerScaled {R : Subring K} (hR : R ≤ v.integer) {m : ℕ} (μ : v.integer) (Q : v.integer →+* F)
    (s : Fin m → F) : (Desingularization.HenselianFunctions.evalPoint Q s).comp (mapToIntegerScaled hR μ) = Desingularization.HenselianFunctions.evalPoint (Q.comp (Subring.inclusion hR)) fun i => Q μ * s i := by
  unfold mapToIntegerScaled
  rw [← RingHom.comp_assoc, Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_scaleVars, Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_map]

theorem isHenselianMap_comp_mapToIntegerScaled {R : Subring K} (hR : R ≤ v.integer) {m : ℕ} (μ : v.integer) :
    IsHenselianMap (F := F) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R m) C C (fun ω => ω.comp (mapToIntegerScaled hR μ)) := by
  refine isHenselianMap_precomp_ringHom _ (fun p hp => ?_) (fun c => ⟨Subring.inclusion hR c, by simp [mapToIntegerScaled, Desingularization.HenselianFunctions.scaleVars]⟩)
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R m ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer m).comap (mapToIntegerScaled hR μ) := Ideal.span_le.2 (by
    rintro _ ⟨r, hr, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have hC : mapToIntegerScaled hR μ (C r : MvPolynomial (Fin m) R) = C (Subring.inclusion hR r) := by
      simp [mapToIntegerScaled, Desingularization.HenselianFunctions.scaleVars]
    rw [hC]
    exact Ideal.subset_span ⟨_, hr, rfl⟩)
  exact hle hp

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
