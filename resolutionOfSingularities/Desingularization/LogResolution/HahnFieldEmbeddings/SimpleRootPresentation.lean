import Desingularization.HenselianFunctions.OverconvergentEvaluation
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.HahnEmbedding.GradedTrivialAutomorphisms
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.GaussExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.IsPresentedFunction

universe u

section
variable {k K : Type u} [Field k] [Field K] {γg : Subfield K} [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [IsUltrametricDist F] [Algebra k F]

theorem isAdmissible_evalPoint {e : ℕ} {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {s : Fin e → F} (hs : ∀ i, ‖s i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s) :=
  Desingularization.HenselianFunctions.Overconvergence.isAdmissible_evalPoint v v.integer le_rfl (restrictPoint P v.integer) (fun r => hP r) s hs

noncomputable def integerInv (r : v.integer) (hr : v (r : K) = 1) : v.integer :=
  ⟨(r : K)⁻¹, by
    change v (r : K)⁻¹ ≤ 1
    rw [map_inv₀, hr, inv_one]⟩

theorem integerInv_mul (r : v.integer) (hr : v (r : K) = 1) : integerInv r hr * r = 1 := by
  have h0 : (r : K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hr
    exact zero_ne_one hr
  apply Subtype.ext
  change (r : K)⁻¹ * r = 1
  exact inv_mul_cancel₀ h0

theorem evalPoint_C {e : ℕ} (Q : v.integer →+* F) (s : Fin e → F) (r : v.integer) : Desingularization.HenselianFunctions.evalPoint Q s (C r) = Q r := by
  simp [Desingularization.HenselianFunctions.evalPoint]

end
end Desingularization.LogResolution.AdditiveWords.GaussExtension
