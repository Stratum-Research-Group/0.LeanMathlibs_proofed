import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData.NaturalChartData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRing.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.SmoothCoordinateChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.LocalizedRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.PushoutPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.ReductionMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift.UnitPolynomialLifts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReadingOnReductionRings
open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

section

variable {p : ℕ} [Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.TiltReadOnReductionRings (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalCharts.NaturalChartData Bs X ρ)
    (_tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p D.chart.S) (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.UnitPolynomialLift D.deformation) (Jd : Localization.Away L.denominator)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (σ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.pushoutRing L Jd →+* O),
    (∀ i, Vp.v (σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.coordinate L Jd i)) < 1) → (∀ k, Vp.v (σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap L Jd k) - σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd k)) < 1) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp D.chart.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom (σ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd))) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.IsTiltReading D Vp (σ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd)) (fun i => σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.coordinate L Jd i)) (σ.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap L Jd))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.tiltReductionRings_of (hrd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.TiltReadOnReductionRings.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ComparisonRingExists.{u} p := by
  intro sB Bs s X ρ D tb
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ModPRing D.chart.S p) := D.chart_isStrict.1
  obtain ⟨L⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.unitPolynomialLift_nonempty D.deformation
  obtain ⟨Jd, hJd, hsm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.EtaleJacobian.coordinateChange_smooth D.chart.C tb L.denominator L.coordinates (fun k => by
    have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.sub_evalAtZero_mem L.denominator L.constantCoeff_denominator (L.coordinates k)
    rw [(L.coordinates_spec k).2] at hmem
    exact hmem)
  have hs : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.polynomialLift L Jd).Smooth := hsm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.unitProduct L) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.prime_eq_zero L Jd)
  refine ⟨{
    Carrier := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.pushoutRing L Jd
    firstMap := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap L Jd
    secondMap := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap L Jd
    coordinates := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.coordinate L Jd
    firstMap_smooth := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.firstMap_smooth L Jd tb
    secondMap_smooth := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap_smooth L Jd hs
    secondMap_eq_firstMap_mul_unit := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.secondMap_eq_firstMap_mul_unit L Jd
    isTiltReading_of_point := fun O _ _ _ Vp _ _ σ hβ hk hT => hrd D tb L Jd O Vp σ hβ hk hT
    exists_point := fun O _ _ _ Vp _ _ τb β _ hβ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReductionRings.exists_pushout_point L Jd hJd Vp τb β hβ }⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltGeometry.ReadingOnReductionRings
