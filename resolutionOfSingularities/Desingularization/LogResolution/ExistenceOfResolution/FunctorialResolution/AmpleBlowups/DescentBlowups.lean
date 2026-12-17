import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentLift.DescentLiftExists
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.DescentBlowups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.isReduced_of_isRegularLocalRing {X : Scheme.{u}} (h : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := h x
    infer_instance
  exact isReduced_of_isReduced_stalk X

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.descentBlowup_of_ample (p : ℕ) [Fact p.Prime] (hReg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.DescentLineBundleRelativelyAmple.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ComparisonAmpleness.ComparisonMapBirational.{u} p)
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.ProperBirationalAmpleIsBlowup.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.DescentBlowupAtExponents.{u} p := by
  intro Tr hR κ E hflat hadm δ0 X hX
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E X.D := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isDescentModel_of_isDescentDatum hX.1
  have hnorm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X.D.Nu := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.finiteType_quasiCompact_separated_normal_of_normalizedBlowup_unitIdeal hX.1.2.2.2.2.2.1).2.2.2
  obtain ⟨-, h2, h3, h4, h5, -⟩ := h0
  have hred : IsReduced X.D.U.Ifff.subscheme :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.isReduced_of_isRegularLocalRing (hReg Tr hR κ X.D.Er X.D.U h2 h3 h4 h5).2.1
  obtain ⟨E1, E2, -, -, hamp⟩ := hA Tr hR κ E hflat hadm X.D (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isDescentModel_of_isDescentDatum hX.1)
  have : IsNoetherian X.D.Nu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isNoetherian_normalizedBlowup X.D hX.1.2.2.2.2.2.1
  have : IsProper X.D.φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isProper_descentMap hReg hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isDescentModel_of_isDescentDatum hX.1)
  obtain ⟨n, hn⟩ := hS X.D.Nu X.D.U.Ifff.subscheme X.D.φ (X.D.centerIdealProduct ⟨E1, E2, 0, 0⟩) hnorm hred
    (hB Tr hR κ E hflat hadm X.D (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isDescentModel_of_isDescentDatum hX.1)) hamp
  exact ⟨E1, E2, n, hn⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleBlowups.DescentBlowups
