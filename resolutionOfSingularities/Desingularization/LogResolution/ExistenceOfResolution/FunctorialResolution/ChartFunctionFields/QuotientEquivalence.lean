import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrincipalChartDistance.TransportConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.QuotientEquivalence
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.quotientEquiv (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) : (c.S ⧸ Ideal.span {c.C.equation p}) ≃+* c.A :=
  (Ideal.quotEquivOfEq c.ker.symm).trans (RingHom.quotientKerEquivOfSurjective c.surj)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.quotientEquiv_mk (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (s : c.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.quotientEquiv c (Ideal.Quotient.mk _ s) = c.σ s := rfl

end

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
  [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.toAlgHom_self_apply (x : Kf) : (IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf Kf) x = x := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartFunctionFields.QuotientEquivalence
