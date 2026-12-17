import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AwayToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GenericPointRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
open NNReal
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

noncomputable def chartSectionHom {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : BoundaryZariskiChart p π U) : c.S →+* K' :=
  (algebraMap K K').comp ((c.A.val : c.A →ₐ[k] K).toRingHom.comp c.σ)

theorem sectionValue_eq_chartSectionHom {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : BoundaryZariskiChart p π U) (s : c.S) :
    sectionValue (K' := K') c s = chartSectionHom (K' := K') c s := rfl

theorem zpow_mem_of_isUnitIn {R : Subalgebra k K'} {x : K'} (hx : IsUnitIn R x) (n : ℤ) : x ^ n ∈ R := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact R.pow_mem hx.1 n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact R.pow_mem hx.2.2 _

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart
