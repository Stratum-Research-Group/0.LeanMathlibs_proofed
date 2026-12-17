import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.NearWordValuationBound
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v) {n e M M' D : ℕ}

theorem coeff_coeff_mem_of_forall_mem_support {R : Subring K} {M M' : ℕ} (p : MvPolynomial (Fin M') (MvPolynomial (Fin M) v.integer))
    (h : ∀ d ∈ p.support, ∀ a ∈ (p.coeff d).support, (((p.coeff d).coeff a : v.integer) : K) ∈ R) :
    ∀ d a, (((p.coeff d).coeff a : v.integer) : K) ∈ R := by
  intro d a
  by_cases hd : d ∈ p.support
  · by_cases ha : a ∈ (p.coeff d).support
    · exact h d hd a ha
    · rw [MvPolynomial.notMem_support_iff.1 ha]; exact R.zero_mem
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp only [MvPolynomial.coeff_zero_apply]; exact R.zero_mem

theorem isCloseOnChart_self (i : 𝒜.ι) (tt : Finset (𝒜.R i)) (θ' : ℝ≥0) (Q : 𝒜.R i →+* F) : IsCloseOnChart 𝒜 i tt θ' Q Q :=
  ⟨⟨0, zero_lt_one, fun f => by simp⟩, fun t _ => by simp, fun x hx => by simp⟩

end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
