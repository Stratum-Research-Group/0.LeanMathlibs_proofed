import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.IdealSupportOfDescent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberRegularity.UnitParameter
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberRegularity.admissible_of_isDescentDatum {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents}
    {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E :=
  ⟨D.Er, D.q, D.t, h.1, h.2.1, h.2.2.1, h.2.2.2.1, D.U, h.2.2.2.2.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberRegularity.isRegularLocalRing_fiber_of_isUnit_parameter (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberRegularOffBoundary.{u} p := by
  intro Tr κ δ E X hin z hz
  have hD := hin.2.2.1.1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.stalksRegularAwayFromBoundary_of_descentQuasiCoherent _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.descent_maps_quasiCompact Tr hin.1 κ E hin.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberRegularity.admissible_of_isDescentDatum hD) δ X.D
    hD z hz

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberRegularity.UnitParameter
