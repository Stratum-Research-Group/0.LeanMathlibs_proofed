import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackSquares
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.blowup_quasiCompact : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.BlowupQuasiCompact.{u} := by
  intro X Z _ π I h
  exact _root_.Desingularization.Blowup.quasiCompact_of_isBlowupAlongIdealSheaf (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π I from h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_of_finiteType_quasiCompact {X Y : Scheme.{u}} (f : X ⟶ Y) [IsNoetherian Y] [LocallyOfFiniteType f] [QuasiCompact f] :
    IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact {}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.normalized_blowup_noetherian : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.NormalizedBlowupNoetherian.{u} := by
  intro S W _ π I h
  obtain ⟨B, b, ν, hb, hνb, hfin, -⟩ := h
  have : LocallyOfFiniteType b :=
    _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b I from hb)
  have : QuasiCompact b := _root_.Desingularization.Blowup.quasiCompact_of_isBlowupAlongIdealSheaf (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b I from hb)
  have : IsFinite ν := hfin
  subst hνb
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_of_finiteType_quasiCompact (ν ≫ b), inferInstance⟩

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_lifted_fiber_subscheme (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : IsNoetherian Er.I.subscheme := by
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have := Er.lft
  have := Er.qc
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_of_finiteType_quasiCompact Er.s
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_of_finiteType_quasiCompact Er.I.subschemeι

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.descent_maps_quasiCompact : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.DescentMapsQuasiCompact.{u} p := by
  intro Tr hTr κ δ E D hE hD
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_lifted_fiber_subscheme D.Er
  obtain ⟨hNuN, hνQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.normalized_blowup_noetherian _ _ D.ν _ hD.2.2.2.2.2.1
  have hq : QuasiCompact D.q :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hD.1.1.1.flip inferInstance
  refine ⟨inferInstance, ?_⟩
  have : QuasiCompact (D.U.T2.level κ.L').2.str := (D.U.T2.level κ.L').2.crs.2.2.1
  have : CompactSpace (D.U.T2.level κ.L').2.V :=
    QuasiCompact.compactSpace_of_compactSpace (D.U.T2.level κ.L').2.str
  have : CompactSpace D.U.Ifff.subscheme := QuasiCompact.compactSpace_of_compactSpace D.U.Ifff.subschemeι
  have : QuasiSeparated (terminal.from D.Nu) := (quasiSeparatedSpace_iff_quasiSeparated _).1 inferInstance
  have : QuasiCompact (D.φ ≫ terminal.from D.Nu) := by
    rw [terminalIsTerminal.hom_ext (D.φ ≫ terminal.from D.Nu) (terminal.from _)]
    exact (compactSpace_iff_quasiCompact _).1 inferInstance
  exact QuasiCompact.of_comp D.φ (terminal.from D.Nu)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
