import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolydiscJacobianBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FormalExpansionMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartMapSubstitution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLiftFormalExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.TeichmullerCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.PolyradiusRescaling
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.JacobianDeterminantBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltNormRescaling
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance MvPowerSeries
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_congr_span (V : PerfectCompleteValuation p O) {ξ ξ' : WittVector p O}
    (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  have e : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span {WittVector.teichmuller p c, ξ'} := fun c => by
    rw [Ideal.span_insert, h, ← Ideal.span_insert]
  simp only [e]

theorem rescaleByPolyradius_X {n : ℕ} (ρ : Fin n → O) (i : Fin n) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius ρ (X i : MvPowerSeries (Fin n) (WittVector p O)) =
      algebraMap (WittVector p O) _ (WittVector.teichmuller p (ρ i)) * X i := by
  ext m
  classical
  rw [← MvPowerSeries.c_eq_algebraMap]
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.rescaleByPolyradius, coeff_rescale, coeff_X, coeff_C_mul]
  split_ifs with hm
  · subst hm; simp [Finsupp.prod_single_index]
  · simp

theorem one_ne_zero_of_perfectCompleteValuation (V : PerfectCompleteValuation p O) : (1 : O) ≠ 0 := fun h1 => by
  have := congrArg V.v h1
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.UntiltNormRescaling
