import Desingularization.LogResolution.StableChartRefinement.ChainStateCancellation
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] {γg : Subfield K} [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]

noncomputable def scaledMapToValuationInteger {R : Subring K} (hR : R ≤ v.integer) {m : ℕ} (μ : v.integer) :
    MvPolynomial (Fin m) R →+* MvPolynomial (Fin m) v.integer :=
  ((Desingularization.HenselianFunctions.scaleVars μ : MvPolynomial (Fin m) v.integer →ₐ[v.integer] _).toRingHom).comp
    (MvPolynomial.map (Subring.inclusion hR))

omit [CompleteSpace F] [IsAlgClosed F] in
theorem evalPoint_comp_scaledMapToValuationInteger {R : Subring K} (hR : R ≤ v.integer) {m : ℕ} (μ : v.integer) (Q : v.integer →+* F)
    (s : Fin m → F) : (Desingularization.HenselianFunctions.evalPoint Q s).comp (scaledMapToValuationInteger hR μ) = Desingularization.HenselianFunctions.evalPoint (Q.comp (Subring.inclusion hR)) fun i => Q μ * s i := by
  unfold scaledMapToValuationInteger
  rw [← RingHom.comp_assoc, Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_scaleVars, Desingularization.HenselianFunctions.Overconvergence.evalPoint_comp_map]

theorem isHenselianMap_comp_scaledMapToValuationInteger {R : Subring K} (hR : R ≤ v.integer) (hγ : γg.toSubring ≤ R) {m : ℕ} (μ : v.integer) :
    IsHenselianMap (F := F) (groundPolynomial γg v.integer m) (groundPolynomial γg R m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R m) C C (fun ω => ω.comp (scaledMapToValuationInteger hR μ)) := by
  refine isHenselianMap_comp_ringHom _ (fun p hp => ?_) (fun c => ⟨Subring.inclusion hR c, by simp [scaledMapToValuationInteger, Desingularization.HenselianFunctions.scaleVars]⟩)
    (groundPolynomial_map hγ hR _ fun r => by simp [scaledMapToValuationInteger, Desingularization.HenselianFunctions.scaleVars])
  have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R m ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer m).comap (scaledMapToValuationInteger hR μ) := Ideal.span_le.2 (by
    rintro _ ⟨r, hr, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have : scaledMapToValuationInteger hR μ (C r : MvPolynomial (Fin m) R) = C (Subring.inclusion hR r) := by simp [scaledMapToValuationInteger, Desingularization.HenselianFunctions.scaleVars]
    rw [this]
    exact Ideal.subset_span ⟨_, hr, rfl⟩)
  exact this hp

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
