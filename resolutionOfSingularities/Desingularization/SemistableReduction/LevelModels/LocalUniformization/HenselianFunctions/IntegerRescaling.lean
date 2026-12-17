import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChainStateCancellation
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

noncomputable def rescaleToInteger {R : Subring K} (hR : R ≤ v.integer) {m : ℕ} (μ : v.integer) :
    MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) v.integer :=
  ((scaleVars μ : MvPolynomial (Fin m) v.integer →ₐ[v.integer] _).toRingHom).comp
    (MvPolynomial.map (Subring.inclusion hR))

omit [CompleteSpace F] [IsAlgClosed F] in
theorem evalPoint_comp_rescaleToInteger {R : Subring K} (hR : R ≤ v.integer) {m : ℕ} (μ : v.integer) (Q : v.integer →+* F)
    (s : Fin m → F) : (evalPoint Q s).comp (rescaleToInteger hR μ) = evalPoint (Q.comp (Subring.inclusion hR)) fun i => Q μ * s i := by
  unfold rescaleToInteger
  rw [← RingHom.comp_assoc, HenselSolutions.evalPoint_comp_scaleVars, HenselSolutions.evalPoint_comp_map]

theorem isHenselianMap_comp_rescaleToInteger {R : Subring K} (hR : R ≤ v.integer) {m : ℕ} (μ : v.integer) :
    IsHenselianMap (F := F) (extendedMaximalIdeal v v.integer m) (extendedMaximalIdeal v R m) C C (fun ω => ω.comp (rescaleToInteger hR μ)) := by
  refine isHenselianMap_comp_ringHom _ (fun p hp => ?_) (fun c => ⟨Subring.inclusion hR c, by simp [rescaleToInteger, scaleVars]⟩)
  have hle : extendedMaximalIdeal v R m ≤ (extendedMaximalIdeal v v.integer m).comap (rescaleToInteger hR μ) := Ideal.span_le.2 (by
    rintro _ ⟨r, hr, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have hC : rescaleToInteger hR μ (C r : MvPolynomial (Fin m) R) = C (Subring.inclusion hR r) := by
      simp [rescaleToInteger, scaleVars]
    rw [hC]
    exact Ideal.subset_span ⟨_, hr, rfl⟩)
  exact hle hp

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
