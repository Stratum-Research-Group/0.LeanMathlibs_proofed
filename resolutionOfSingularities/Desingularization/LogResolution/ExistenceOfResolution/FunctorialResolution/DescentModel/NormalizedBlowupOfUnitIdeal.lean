import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositionOfNormalizedBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isDescentModel_of_isDescentDatum {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
    {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E D := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isIso_of_isBlowup_unitIdeal {X X' : Scheme.{u}} {b : X' ⟶ X} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong b ⊤) : IsIso b := by
  obtain ⟨-, hU⟩ := h
  have hec : ∀ (W : Scheme.{u}) (g : W ⟶ X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((⊤ : X.IdealSheafData).comap g) := by
    intro W g
    rw [Scheme.IdealSheafData.comap_top]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_top
  obtain ⟨s, hs, -⟩ := hU X (𝟙 X) (hec _ _)
  have hbs : b ≫ s = 𝟙 X' :=
    (hU X' b (hec _ _)).unique (by rw [Category.assoc, hs, Category.comp_id]) (Category.id_comp b)
  exact ⟨⟨s, hbs, hs⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.finiteType_quasiCompact_separated_normal_of_normalizedBlowup_unitIdeal {X Y : Scheme.{u}} {ν : Y ⟶ X} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) :
    LocallyOfFiniteType ν ∧ QuasiCompact ν ∧ IsSeparated ν ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme Y := by
  obtain ⟨B, b, ν', hb, hcomp, hfin, hN, -⟩ := h
  have : IsIso b := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isIso_of_isBlowup_unitIdeal hb
  have : IsFinite ν' := hfin
  subst hcomp
  exact ⟨inferInstance, inferInstance, inferInstance, hN⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isNoetherian_normalizedBlowup {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup D.ν ⊤) : IsNoetherian D.Nu := by
  obtain ⟨h1, h2, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.finiteType_quasiCompact_separated_normal_of_normalizedBlowup_unitIdeal h
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := inferInstance
  have : LocallyOfFiniteType D.Er.s := D.Er.lft
  have : QuasiCompact D.Er.s := D.Er.qc
  let g : D.Nu ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) := D.ν ≫ D.Er.I.subschemeι ≫ D.Er.s
  have : LocallyOfFiniteType g := inferInstance
  have : QuasiCompact g := inferInstance
  have : IsLocallyNoetherian D.Nu := LocallyOfFiniteType.isLocallyNoetherian g
  have : CompactSpace D.Nu := QuasiCompact.compactSpace_of_compactSpace g
  exact {}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isReduced_of_normalizedBlowup_unitIdeal {X Y : Scheme.{u}} {ν : Y ⟶ X} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤) : IsReduced Y := by
  obtain ⟨-, -, -, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.finiteType_quasiCompact_separated_normal_of_normalizedBlowup_unitIdeal h
  have : ∀ x : Y, _root_.IsReduced (Y.presheaf.stalk x) := fun x => by
    have := (hN x).1
    infer_instance
  exact isReduced_of_isReduced_stalk _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.isProper_descentMap {p : ℕ} [Fact p.Prime] (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s}
    (hTr : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr) {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E D) :
    IsProper D.φ := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, -⟩ := h0
  obtain ⟨hpr, -⟩ := hRS Tr hTr κ D.Er D.U h2 h3 h4 h5
  obtain ⟨-, -, hsep, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.finiteType_quasiCompact_separated_normal_of_normalizedBlowup_unitIdeal h6
  have : IsProper (D.φ ≫ D.ν ≫ D.Er.I.subschemeι) := by rw [h7]; exact hpr
  exact IsProper.of_comp D.φ (D.ν ≫ D.Er.I.subschemeι)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.NormalizedBlowupOfUnitIdeal
