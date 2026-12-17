import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationCentre.CentresOfRealizingCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VarietyValuativeSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointOfCentre.CentreHom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]
  {Y : Scheme.{u}} {UB : Y.Opens} [IsIntegral UB] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (MB : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (y : (UB : Scheme.{u}))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointOfCentre.centreHom (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (MB.point y)) : (UB : Scheme.{u}).presheaf.stalk y →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ :=
  P.η.toRingHom.comp ((Subalgebra.inclusion hc.1).toRingHom.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkEquivPoint MB y).toRingHom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointOfCentre.germ_mem_valuationRing (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (MB.point y)) (a : (UB : Scheme.{u}).presheaf.stalk y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField MB y a ∈ P.R :=
  hc.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkEquivPoint MB y a).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointOfCentre.centreHom_apply (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (MB.point y)) (a : (UB : Scheme.{u}).presheaf.stalk y) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointOfCentre.centreHom Vp MB P y hc a = P.η ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField MB y a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointOfCentre.germ_mem_valuationRing Vp MB P y hc a⟩ := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointOfCentre.CentreHom
