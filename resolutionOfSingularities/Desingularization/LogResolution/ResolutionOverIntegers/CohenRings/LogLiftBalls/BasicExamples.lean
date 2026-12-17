import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.NormalizedBlowupChartPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartExamples

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (V : PerfectCompleteValuation p O)

theorem cardinal_pUnit_lt_resClasses : Cardinal.mk PUnit.{u + 1} < Cardinal.mk (ResClasses V) := by
  rw [Cardinal.mk_eq_one, Cardinal.one_lt_iff_nontrivial]
  obtain ⟨w, hw⟩ := V.res_infinite {0}
  have h1 := hw 0 (Finset.mem_singleton_self 0)
  refine ⟨⟨⟨{y | V.v (y - 0) < 1}, 0, rfl⟩, ⟨{y | V.v (y - w) < 1}, w, rfl⟩, fun he => ?_⟩⟩
  have hmem : (0 : O) ∈ {y | V.v (y - w) < 1} := by
    have := congrArg Subtype.val he
    simp only at this
    rw [← this]; simp
  simp only [Set.mem_setOf_eq, zero_sub, Valuation.map_neg] at hmem
  rw [sub_zero] at h1
  exact absurd h1 (ne_of_lt hmem)

section

open MvPolynomial

instance instIsPrimeSpanX (N : ℕ) (i : Fin N) :
    (Ideal.span {(MvPolynomial.X i : MvPolynomial (Fin N) ℤ)}).IsPrime := by
  have hX : Prime (MvPolynomial.X i : MvPolynomial (Fin N) ℤ) := by
    let e : MvPolynomial (Fin N) ℤ ≃ₐ[ℤ] Polynomial (MvPolynomial {j // j ≠ i} ℤ) :=
      (MvPolynomial.renameEquiv ℤ (Equiv.optionSubtypeNe i).symm).trans
        (MvPolynomial.optionEquivLeft ℤ {j // j ≠ i})
    have he : e (MvPolynomial.X i) = Polynomial.X := by
      first
        | simp [e]
        | (show MvPolynomial.optionEquivLeft ℤ {j // j ≠ i}
              (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm (MvPolynomial.X i)) = _
           rw [MvPolynomial.rename_X, Equiv.optionSubtypeNe_symm_self,
             MvPolynomial.optionEquivLeft_X_none])
    have hp : Prime (e (MvPolynomial.X i)) := by
      rw [he]; exact Polynomial.prime_X
    first
      | exact (MulEquiv.prime_iff e).mp hp
      | exact (MulEquiv.prime_iff e).mpr hp
      | exact (MulEquiv.prime_iff (e : MvPolynomial (Fin N) ℤ ≃* _)).mp hp
      | exact (MulEquiv.prime_iff (e : MvPolynomial (Fin N) ℤ ≃* _)).mpr hp
  exact (Ideal.span_singleton_prime hX.ne_zero).mpr hX

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartExamples
