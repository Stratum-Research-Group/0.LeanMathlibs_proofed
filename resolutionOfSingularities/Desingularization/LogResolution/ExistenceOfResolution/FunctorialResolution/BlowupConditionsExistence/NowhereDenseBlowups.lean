import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.ReplaceBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.NormalizedBlowupOfFiber
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.NowhereDenseBlowups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.isReduced_of_isNormalScheme (X : Scheme.{u}) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X) : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := (h x).1
    infer_instance
  exact isReduced_of_isReduced_stalk X

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.isNoetherian_and_isReduced_normalization {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {δ0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ0 E D) : IsNoetherian D.Nu ∧ IsReduced D.Nu := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := h
  have := D.Er.lft
  have := D.Er.qc
  have : IsNoetherian D.Er.I.subscheme :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentExistence.isNoetherian_of_finiteType_over_localization (p := p) (D.Er.I.subschemeι ≫ D.Er.s)
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.normalized_blowup_noetherian _ _ D.ν ⊤ h6).1, ?_⟩
  obtain ⟨-, -, -, -, -, -, hN, -⟩ := h6
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.isReduced_of_isNormalScheme _ hN

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.exists_blowup_conditions_of_blowup_of_nowhere_dense (hBl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.DescentBlowupAtExponents.{u} p) (hND : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.DescentSupportsNowhereDense.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.NormalizedBlowupCompositionPushforward.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.ExistsBlowupConditions.{u} p := by
  intro Tr hR κ E hF hA δ0 X hX
  obtain ⟨E1, E2, n1, hb⟩ := hBl Tr hR κ E hF hA δ0 X hX
  obtain ⟨hIS, hJp⟩ := hND Tr hR κ E hF hA δ0 X hX
  obtain ⟨hNo, hRe⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.isNoetherian_and_isReduced_normalization X.D hX.1
  obtain ⟨d₀, hd⟩ := hP X.D.Nu X.D.U.Ifff.subscheme X.FS X.D.φ X.σ (X.D.pushforwardProductIdeal ⟨E1, E2, n1, 0⟩) X.D.weightIdealProduct
    (hJp _) hIS hb hX.2
  exact ⟨⟨E1, E2, n1, d₀⟩, hb, hd d₀ le_rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupConditionsExistence.NowhereDenseBlowups
