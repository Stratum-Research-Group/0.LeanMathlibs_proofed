import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.ChartEquivalenceTransport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.FunctionFieldPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.UntiltPointsOfSpecPoints
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.PointOfTiltPoint
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.LocalizationInstances
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltValuationBound
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.CenterDictionary
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology

universe u

section

section
variable (p : ℕ) [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.ringHom_ext_intLocalization {B : Type*} [Semiring B] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* B) : f = g := by
  letI : Algebra ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := Ring.toIntAlgebra _
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.isLocalization.{u} p this
  exact IsLocalization.ringHom_ext (Ideal.span {(p : ℤ)}).primeCompl (RingHom.ext_int _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.ringHom_ext_uliftZMod {B : Type*} [Semiring B] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* B) : f = g := by
  ext x
  have h := Subsingleton.elim
    (f.comp (ULift.ringEquiv.symm : ZMod p ≃+* ULift.{u} (ZMod p)).toRingHom)
    (g.comp (ULift.ringEquiv.symm : ZMod p ≃+* ULift.{u} (ZMod p)).toRingHom)
  exact congrArg (fun φ => φ x.down) h

end

section
variable (p : ℕ) [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.center_dictionary_of_points (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.BaseModelPointsExist.{u} p) (hY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.TowerModelPointsExist.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelDictionaryExists.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb _ hCH hZ R _ _ MW MY hA hTie hMT
  intro O _ _ _ Vp _ _ _ _ j τb hCh hCo _ _ P' ρ' hP' hρ'
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (χ.C.equation p)) := hCh.2
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (χ.C.equation p))) := (hC _ hd).2.1
  haveI : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltDomain.isDomain Vp
  have hPW := (hW s T Θ X J K W ν χ L γ tb Jb hCH hZ R MW MY hA hTie hMT).1
  have hPY := (hY s T Θ X J K W ν χ L γ tb Jb hCH hZ R MW MY hA hTie hMT).1
  have hk : ∀ f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp (j (χ.C.equation p)), f = g := fun f g => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.ringHom_ext_intLocalization p f g
  have hkb : ∀ f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* FractionRing O, f = g := fun f g => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.ringHom_ext_uliftZMod p f g
  have hlin := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint_isLinear Vp MY ρ' hkb
  have tieW : ∀ (x : R.doubleChart.R) (t : R.doubleChart.S), Ideal.Quotient.mk _ t = R.doubleChart.ι x →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField MW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.germ ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction ν χ (R.ringEquiv.symm t))) = (x : R.GenericField) := by
    intro x t ht
    refine hMT.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') x (R.ringEquiv.symm t) ?_
    rw [← ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientBoundaryMap, Ideal.quotientMap_mk]
    simp
  have tieY : ∀ (x : R.doubleChart.Rb) (t : R.doubleChart.S), Ideal.Quotient.mk _ t = R.doubleChart.ιb x →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField MY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage ρ') ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage ρ') trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb (R.ringEquiv.symm t))) =
        (x : R.SpecialField) := by
    intro x t ht
    refine hMT.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage ρ') x (R.ringEquiv.symm t) ?_
    rw [← ht, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.quotientPrimeMap, Ideal.quotientMap_mk]
    simp
  have valW : ∀ t : R.doubleChart.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp (j (χ.C.equation p))) P'
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.germ ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction ν χ (R.ringEquiv.symm t))) =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (χ.C.equation p))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp (j (χ.C.equation p)))
          (Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) (j (R.ringEquiv.symm t))) := by
    intro t
    rw [← TopCat.Presheaf.germ_stalkSpecializes_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf
      (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P' ∈ (⊤ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).Opens) from trivial) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage_specializes P'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField_specializes, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkClosedPointTo_germ_top,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.pullbackChartFunction_global_eq ν χ j P' hP']
  have valY : ∀ t : R.doubleChart.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField (FractionRing O) ρ'
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage ρ') trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb (R.ringEquiv.symm t))) =
        algebraMap O (FractionRing O) (τb (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) (R.ringEquiv.symm t))) := by
    intro t
    rw [← TopCat.Presheaf.germ_stalkSpecializes_apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf
      (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage ρ' ∈ (⊤ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).Opens) from trivial) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage_specializes ρ'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkToField_specializes, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.stalkClosedPointTo_germ_top,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltChartFunction_global_eq T Θ χ L tb Jb τb ρ' hρ']
  obtain ⟨τ₀, hτ₀⟩ := hCh.1
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint Vp MW (j (χ.C.equation p)) hd P' hk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint Vp MY ρ',
    ⟨j.comp R.ringEquiv.symm.toRingHom, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb).comp R.ringEquiv.symm.toRingHom, ?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.correspond_comp_chartEquiv R Vp hCo⟩,
    ⟨(hPW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P')).1, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC _, ⟨rfl, fun _ => rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint_centre Vp MW _ hd P' hk hC⟩,
    ⟨(hPY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage ρ')).1, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.pointOfTiltPoint _ hlin, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.tiltPoint_over_pointOfTiltPoint _ hlin,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint_centre Vp MY ρ' hkb⟩,
    fun g => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint_valuation Vp MW _ hd P' hk hC g, fun g => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint_valuation Vp MY ρ' g⟩
  · refine ⟨fun x => ?_, fun a => ?_, ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.isLift_comp_chartEquiv R Vp hτ₀⟩, ?_, ?_, fun x t ht => ?_⟩
    · obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (R.doubleChart.ι x)
      rw [← tieW x t ht]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point MW _
    · exact congrArg (fun φ => φ a)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.ringHom_ext_intLocalization p ((j.comp R.ringEquiv.symm.toRingHom).comp R.doubleChart.algΛ) (algebraMap _ _))
    · show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ((j.comp R.ringEquiv.symm.toRingHom) (R.doubleChart.C.equation p))
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_chartEquiv_definingElement]
      exact hd
    · show Ideal.span {(j.comp R.ringEquiv.symm.toRingHom) (R.doubleChart.C.equation p)} = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.comp_chartEquiv_definingElement]
      rfl
    · have key : ∀ hx : (x : R.GenericField) ∈ MW.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField MW (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp (j (χ.C.equation p))) P' ⟨(x : R.GenericField), hx⟩ =
          algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (χ.C.equation p))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp (j (χ.C.equation p)))
            (Ideal.Quotient.mk (Ideal.span {j (χ.C.equation p)}) ((j.comp R.ringEquiv.symm.toRingHom) t)) := by
        intro hx
        have e : (⟨(x : R.GenericField), hx⟩ : MW.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')) =
            ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField MW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ).presheaf.germ ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.baseFunction ν χ (R.ringEquiv.symm t))),
              _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point MW _⟩ :=
          Subtype.ext (tieW x t ht).symm
        rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_eval, valW]
        rfl
      exact key _
  · refine ⟨fun x => ?_, fun a t ht => ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.isTiltPoint_comp_chartEquiv R Vp hCo.1, fun x t ht => ?_⟩
    · obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (R.doubleChart.ιb x)
      rw [← tieY x t ht]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point MY _
    · have hle : Ideal.span {((p : ℕ) : R.doubleChart.S)} ≤
          Ideal.comap R.ringEquiv.symm.toRingHom (Ideal.span {((p : ℕ) : χ.S)}) := by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
        show R.ringEquiv.symm ((p : ℕ) : R.doubleChart.S) ∈ _
        rw [map_natCast]
        exact Ideal.subset_span rfl
      have e1 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb).comp R.ringEquiv.symm.toRingHom) t =
          (τb.comp (Ideal.quotientMap _ R.ringEquiv.symm.toRingHom hle)) (Ideal.Quotient.mk _ t) := by
        simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom, Ideal.quotientMap_mk]
      rw [e1, ht]
      exact congrArg (fun φ => φ a)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.ringHom_ext_uliftZMod p ((τb.comp (Ideal.quotientMap _ R.ringEquiv.symm.toRingHom hle)).comp R.doubleChart.algkb)
          (algebraMap _ _))
    · have key : ∀ hx : (x : R.SpecialField) ∈ MY.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage ρ'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField MY (FractionRing O) ρ' ⟨(x : R.SpecialField), hx⟩ =
          algebraMap O (FractionRing O) (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb).comp R.ringEquiv.symm.toRingHom) t) := by
        intro hx
        have e : (⟨(x : R.SpecialField), hx⟩ : MY.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage ρ')) =
            ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField MY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage ρ') ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.tiltTower T Θ χ L tb Jb).presheaf.germ ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage ρ') trivial
              (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.towerFunction T Θ χ L tb Jb (R.ringEquiv.symm t))), _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point MY _⟩ :=
          Subtype.ext (tieY x t ht).symm
        rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_eval, valY]
        rfl
      exact key _

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.CenterDictionary
