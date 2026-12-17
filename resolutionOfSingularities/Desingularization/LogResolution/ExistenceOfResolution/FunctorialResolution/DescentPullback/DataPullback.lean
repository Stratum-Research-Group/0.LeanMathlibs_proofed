import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.ClosedSubschemeSquare
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackSquares
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.TorsorMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalizedBlowupUnique
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.DataPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.normalization_square_isPullback {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {f : E'.EE ⟶ E.EE}
    {D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E} {D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'} (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D) (hD' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E' D')
    (f' : D'.Er.EE ⟶ D.Er.EE) (hf'sq : IsPullback f' D'.q D.q f) (hf'mor : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := D.Er) (E' := D'.Er) f') :
    ∃ h : D'.Nu ⟶ D.Nu, h ≫ D.ν ≫ D.Er.I.subschemeι = D'.ν ≫ D'.Er.I.subschemeι ≫ f' ∧
      IsPullback h (D'.ν ≫ D'.Er.I.subschemeι ≫ D'.q) (D.ν ≫ D.Er.I.subschemeι ≫ D.q) f := by
  obtain ⟨hsm', -, -, hI'⟩ := hf'mor
  obtain ⟨fFx, hsq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.closed_subscheme_pullback_square f' D.Er.I D'.Er.I hI'
  have : Smooth fFx := MorphismProperty.of_isPullback (P := @Smooth) hsq.flip hsm'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_lifted_fiber_subscheme D.Er
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normalized_blowup_smooth_base_change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change _ _ _ D.ν ⊤ fFx hD.2.2.2.2.2.1
  rw [Scheme.IdealSheafData.comap_top] at h1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_lifted_fiber_subscheme D'.Er
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normalized_blowup_unique _ _ _ _ D'.ν _ h1 hD'.2.2.2.2.2.1
  have hg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isPullback_of_iso_pullback D.ν fFx D'.ν e he
  have h2 := hg.paste_vert hsq
  refine ⟨_, ?_, by simpa only [Category.assoc] using h2.paste_vert hf'sq⟩
  simpa only [Category.assoc] using h2.w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.descentData_pullback (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.FiberIdealsCommuteWithPullback.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.DescentDataCommutesWithPullback.{u} p := by
  intro Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD'
  obtain ⟨f', hT⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.exists_torsorMap hf hD hD'
  obtain ⟨h, hc, hh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.normalization_square_isPullback hD hD' f' hT.1 hT.2.1
  obtain ⟨hY, h1, h2, h3⟩ := hF Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD' f' hT h hc hh
  exact ⟨h, hY, hh, h1, h2, h3⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.DataPullback
