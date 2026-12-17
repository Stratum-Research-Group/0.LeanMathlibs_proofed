import Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.NormalizedBlowupPowers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.DominatedPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.IntegrallyClosedBaseModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.ModelsOverPrimeField
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.NormalizedBlowupSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.TiltBaseModel
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.UniformizerUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.NormalizedBlowupsOfCoproducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFiniteSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.TiltChartPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.span_tiltGenerators_eq {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hb : Function.Bijective R.doubleChart.ιb) (eY : ℕ)
    (G : Set (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)})) (tbf : R.specialGenerators → R.doubleChart.Rb)
    (hsp : Ideal.span (Set.range fun f => R.doubleChart.ιb (tbf f)) = Ideal.map R.quotientPrimeMap (Ideal.span G ^ eY)) :
    Ideal.span (Set.range tbf) =
      Ideal.span ((RingEquiv.ofBijective R.doubleChart.ιb hb).symm.toRingHom.comp R.quotientPrimeMap '' G) ^ eY := by
  have h1 := congrArg (Ideal.map (RingEquiv.ofBijective R.doubleChart.ιb hb).symm.toRingHom) hsp
  rw [Ideal.map_span, Ideal.map_map, Ideal.map_pow, Ideal.map_span] at h1
  rw [← h1]
  congr 1
  ext z
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨_, ⟨f, rfl⟩, (RingEquiv.ofBijective R.doubleChart.ιb hb).symm_apply_apply _⟩
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨f, ((RingEquiv.ofBijective R.doubleChart.ιb hb).symm_apply_apply _).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.normalizedBlowup_condition {s : ℕ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (Θ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {J K : X.V.IdealSheafData}
    {W : Scheme.{u}} {ν : W ⟶ X.V} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ}
    {tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S} {Jb : tb.Vb.X.IdealSheafData} (hCH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ChartHypotheses T Θ X J K ν χ L γ tb Jb)
    (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) [IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb)] (MY : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) R.SpecialField)
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R) (hRT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.IsRingCompatible T Θ K χ L tb Jb R)
    (hMY : ∀ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) (b : R.doubleChart.Rb) (x : χ.S), R.doubleChart.ιb b = R.quotientPrimeMap (Ideal.Quotient.mk _ x) →
      MY.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ⊤ y trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb x))) =
        (b : R.SpecialField))
    (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb) : MY.point y ∈ R.specialNormalizedBlowup := by
  obtain ⟨eW, eY, Kb, tf, tbf, -, heY, hNBl, -, -, -, -, htbf, -, hspanY, -⟩ := hRT
  have hL := hCH.2.2.2.2.2.1
  haveI : IsDomain (CommRingCat.of (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)})) := hL.1
  have hb : Function.Bijective R.doubleChart.ιb := hA.2.1
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart R.doubleChart.Rb := hA.2.2.2.2.2.1
  have hs : ∀ z : R.SpecialField, ∃ x y, z = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb x / _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb y := by
    intro z
    obtain ⟨a, ha, b, hb', -, rfl⟩ := hC.2.1 z
    obtain ⟨x, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.exists_tiltRingToField_eq R hb ⟨a, ha⟩
    obtain ⟨x', hx'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.exists_tiltRingToField_eq R hb ⟨b, hb'⟩
    exact ⟨x, x', by rw [hx, hx']⟩
  have hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTowerProj T Θ χ L tb Jb ≫ tb.e.hom) (Kb.comap tb.e.inv) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isNormalizedBlowup_comp_iso hNBl tb.e
  have hJ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.ne_bot_of_isNormalizedBlowup hN y
  have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.point_mem_normalizedBlowupSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizationFinite_uLift_zmod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb) MY _ _ hJ
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_isIntegrallyClosed R hb hs tb hC) hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_compatible T Θ L tb Jb R hb hs MY hMY) y
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).pointSpace ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel R hb hs tb).idealOfSheaf (Kb.comap tb.e.inv)) ⊆
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Kb.comap tb.e.inv))) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.normalizedBlowupSet_mono (by rintro _ ⟨x, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_point_mem R hb hs tb x)
      (by rintro _ ⟨x, rfl⟩; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltBaseModel_ideal R hb hs tb _ x)
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.Denominators.TwistedValuations.NormalizedBlowupPowers.normalizedBlowupSubsetPow _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.Rb)
    (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Kb.comap tb.e.inv))) eY heY
  show MY.point y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec R.doubleChart.Rb) (fun R' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' (R.specialGenerators : Set R.SpecialField))
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.normalizedBlowupSet_mono subset_rfl ?_ (h2 (h1 h0))
  rintro _ ⟨q, hq, rfl⟩
  have hle : R.doubleChart.Rb ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R.doubleChart.Rb q := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hT := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.span_tiltGenerators_eq R hb eY _ tbf hspanY
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.span_image_pow hle _ _ eY hT
  have hTb : (R.doubleChart.Rb.val '' Set.range tbf) = (↑R.specialGenerators : Set R.SpecialField) := by
    ext z
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      rw [show R.doubleChart.Rb.val (tbf f) = (f : R.SpecialField) from htbf f]
      exact f.2
    · intro hz
      exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, htbf ⟨z, hz⟩⟩
  have hSb : R.doubleChart.Rb.val '' ((RingEquiv.ofBijective R.doubleChart.ιb hb).symm.toRingHom.comp R.quotientPrimeMap ''
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Kb.comap tb.e.inv)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.tiltRingToField R hb '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Kb.comap tb.e.inv) := by
    rw [Set.image_image]; rfl
  rw [hTb, hSb] at key
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealPow _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  rw [Submodule.span_eq, key]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.chartModelPoints_tiltChart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.TowerModelPointsExist.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb _ hCH _ R _ _ MW MY hA hRT hMT
  have hMY := hMT.2
  have hnbl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.normalizedBlowup_condition T Θ hCH R MY hA hRT hMY
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hFbX, -⟩ := hRT
  refine ⟨fun y => ⟨hnbl y, ?_⟩, fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.isUnitIn_uniformizer_iff_not_mem_divisor T Θ hCH.2.2.2.2.2.1 hCH.2.2.2.2.2.2.2 R MY hMY y⟩
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hnbl y
  have hpull := hA.2.2.2.2.2.2.2.2.2.1 R0 hR0
  rw [hFbX] at hpull ⊢
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.pullback_eq_of_dominates _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isLocalSubalgebra_point MY y) hR0 hd hpull

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsOfTilt.TiltChartPoints
