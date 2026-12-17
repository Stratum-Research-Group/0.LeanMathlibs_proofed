import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.IdealNormContinuity
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.MixedCharacteristicBase
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization MvPolynomial

universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

noncomputable def homogenize {N : ℕ} (b : Fin (N + 1)) (e : ℕ) (G : MvPolynomial (Fin N) Λ) : MvPolynomial (Fin (N + 1)) Λ :=
  ∑ m ∈ G.support, C (coeff m G) * X b ^ (e - ∑ i ∈ m.support, m i) * ∏ i ∈ m.support, X (b.succAbove i) ^ m i

theorem isHomogeneous_homogenize_totalDegree {N : ℕ} (b : Fin (N + 1)) (G : MvPolynomial (Fin N) Λ) :
    (homogenize b G.totalDegree G).IsHomogeneous G.totalDegree := by
  classical
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hle : ∑ i ∈ m.support, m i ≤ G.totalDegree := by
    have := le_totalDegree hm
    simpa [Finsupp.sum] using this
  have h1 := ((isHomogeneous_C (σ := Fin (N + 1)) (coeff m G)).mul (isHomogeneous_X_pow b
    (G.totalDegree - ∑ i ∈ m.support, m i))).mul (IsHomogeneous.prod m.support
      (fun i => X (b.succAbove i) ^ m i) (fun i => m i) (fun i _ => by simpa using isHomogeneous_X_pow (R := Λ) (b.succAbove i) (m i)))
  convert h1 using 1
  omega

theorem aeval_div_homogenize {N : ℕ} (s : Fin (N + 1) → K) (b : Fin (N + 1)) (hb : s b ≠ 0) (e : ℕ) (G : MvPolynomial (Fin N) Λ) :
    aeval (fun i => s i / s b) (homogenize b e G) = evalAffineChart s b G := by
  classical
  conv_rhs => rw [G.as_sum]
  simp only [homogenize, map_sum, map_mul, map_pow, map_prod, aeval_X, aeval_C, div_self hb, one_pow, mul_one, evalAffineChart,
    aeval_monomial, Finsupp.prod]

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound
