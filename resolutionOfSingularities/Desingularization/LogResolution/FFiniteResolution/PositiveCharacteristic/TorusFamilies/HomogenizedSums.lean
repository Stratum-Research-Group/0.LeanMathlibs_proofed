import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogSubmersions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def liftCoeffs (z : Subalgebra k K) {σ : Type} (F : MvPowerSeries σ K) (h : HasCoeffsIn (z : Set K) F) : MvPowerSeries σ z :=
  fun d => ⟨coeff d F, h d⟩

lemma coeff_liftCoeffs (z : Subalgebra k K) {σ : Type} (F : MvPowerSeries σ K) (h : HasCoeffsIn (z : Set K) F) (d : σ →₀ ℕ) :
    coeff d (liftCoeffs z F h) = ⟨coeff d F, h d⟩ := rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.LogSubmersions
