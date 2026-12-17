import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.AffineValuationTest
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesOnBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.CentresOffIsoLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.CentreOfCompatibleMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ClopenPreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ClosedPointInSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.FractionSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOffSupport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ImageOfClosedPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.SectionValues
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.StalkMapSurjectivity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ValuationAndCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ValuationRingAtGenericPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UniqueDominationSupportSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizingUntiltPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.realized_point_in_support (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointInSupport.{u} p := by
  intro sB Bs s X ρ hOv hCl K W ν hbl hK hcrs UB _ _ _ Kf _ _ _ MB MV MW B hpk O _ _ _ Vp _ hAC hSF χ L γ hχ j hj hz
    P hreal
  obtain ⟨h, hR⟩ := hreal
  have : IsDomain (WittVector p O ⧸ Ideal.span {P.ξ}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist
  set g := Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j with hgdef
  have hcl : IsClopen ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V) := hpk.1.1.preimage ρ.base.hom.continuous
  have hz' : ∃ z, g.base z ∈ ρ ⁻¹ᵁ UB := by
    obtain ⟨z, hz⟩ := hz
    obtain ⟨z', hz'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.spec_map_ringEquiv_surjective (Ideal.quotEquivOfEq h) z
    refine ⟨z', ?_⟩
    rw [hgdef, Scheme.Hom.comp_apply, hz']; exact hz
  have hg : g ⁻¹ᵁ (ρ ⁻¹ᵁ UB) = ⊤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.preimage_eq_top_of_isClopen g _ hcl hz'
  have hRe : P.R = MV.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationRing_eq_localRing_imageOfGenericPoint MV g hg hR
  have hoff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.map_genericPointOfSpec_not_mem_support X Vp χ L γ hχ j hj h
  rw [hOv.2.1, Scheme.IdealSheafData.support_comap] at hoff
  obtain ⟨U, hU, hiso⟩ := hOv.2.2.1
  have hyU : ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg).1 ∈ U := by
    rw [← SetLike.mem_coe, hU]; exact hoff
  have hpt := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.localRing_eq_of_stalkMap_surjective MB MV (ρ ∣_ UB) hpk.1.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.stalkMap_surjective_of_isIso_restrict ρ U hiso UB (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) hyU)
  refine ⟨?_, ?_⟩
  · show P.R ∈ B.F.X
    rw [hpk.1.2.2.1, hRe, hpt]; exact ⟨_, rfl⟩
  · show (1 : Kf) ∈ B.F.π P.R
    rw [hpk.1.2.2.2.1, hRe, hpt]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.GermGenerators.one_mem_idealOfSheaf_of_not_mem_support MB ?_
    intro hm
    rw [Scheme.IdealSheafData.support_comap] at hm
    apply hoff
    have e : UB.ι.base ((ρ ∣_ UB).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg)) = ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg).1 := morphismRestrict_base_coe ρ UB _
    have hm' : UB.ι.base ((ρ ∣_ UB).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg)) ∈ Bs.X.π.support := hm
    rw [e] at hm'
    exact hm'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.realized_point_has_center_in_tower_base (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointHasCenterInTowerBase.{u} p := by
  intro sB Bs s X ρ hOv hCl K W ν hbl hK hcrs UB _ _ _ Kf _ _ _ MB MV MW B hpk O _ _ _ Vp _ hAC hSF χ L γ hχ j hj hz
    P hreal
  obtain ⟨h, hR⟩ := hreal
  have : IsDomain (WittVector p O ⧸ Ideal.span {P.ξ}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist
  have : IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp P.ξ P.dist
  set g := Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j with hgdef
  have hcl : IsClopen ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V) := hpk.1.1.preimage ρ.base.hom.continuous
  have hz' : ∃ z, g.base z ∈ ρ ⁻¹ᵁ UB := by
    obtain ⟨z, hz⟩ := hz
    obtain ⟨z', hz'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.spec_map_ringEquiv_surjective (Ideal.quotEquivOfEq h) z
    refine ⟨z', ?_⟩
    rw [hgdef, Scheme.Hom.comp_apply, hz']; exact hz
  have hg : g ⁻¹ᵁ (ρ ⁻¹ᵁ UB) = ⊤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.preimage_eq_top_of_isClopen g _ hcl hz'
  refine ⟨MB.point ((ρ ∣_ UB).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg)), ?_, ?_⟩
  · show _ ∈ B.F.X
    rw [hpk.1.2.2.1]; exact ⟨_, rfl⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isCentre_map_of_compatible MB MV (ρ ∣_ UB) hpk.1.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg) P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isCentre_imageOfClosedPoint MV g hg hR)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.realized_point_has_center_on_blowup (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointHasCenterOnBlowup.{u} p := by
  intro sB Bs s X ρ hOv hCl K W ν hbl hK hcrs UB _ _ _ Kf _ _ _ MB MV MW B hpk O _ _ _ Vp _ hAC hSF χ L γ hχ j hj hz
    P hreal
  obtain ⟨h, hR⟩ := hreal
  have : IsDomain (WittVector p O ⧸ Ideal.span {P.ξ}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist
  have : IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp P.ξ P.dist
  set g := Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j with hgdef
  have hcl : IsClopen ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V) := hpk.1.1.preimage ρ.base.hom.continuous
  have hz' : ∃ z, g.base z ∈ ρ ⁻¹ᵁ UB := by
    obtain ⟨z, hz⟩ := hz
    obtain ⟨z', hz'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.spec_map_ringEquiv_surjective (Ideal.quotEquivOfEq h) z
    refine ⟨z', ?_⟩
    rw [hgdef, Scheme.Hom.comp_apply, hz']; exact hz
  have hg : g ⁻¹ᵁ (ρ ⁻¹ᵁ UB) = ⊤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.preimage_eq_top_of_isClopen g _ hcl hz'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isNoetherianRing_intLocalization.{u} p
  have : LocallyOfFiniteType X.str := X.crs.2.1
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have hreg : ∀ x : X.V, IsRegularLocalRing (X.V.presheaf.stalk x) := X.crs.2.2.2.2.1
  have hiso := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.normalizedBlowup_isIso_off_centre X.V W K ν hbl hreg
  obtain ⟨w, -, P', hP', -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_centre_of_isIso_off_centre _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.normalizedBlowup_isIso_off_centre X K hK W ν hbl χ L γ hχ Vp j hj
  set hl := Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) ≫ P' with hldef
  have hh : hl ≫ ν = g := by rw [hldef, Category.assoc, hP']
  have hhW : hl ⁻¹ᵁ (ν ⁻¹ᵁ (ρ ⁻¹ᵁ UB)) = ⊤ := by
    have e : (hl ≫ ν) ⁻¹ᵁ (ρ ⁻¹ᵁ UB) = ⊤ := by rw [hh]; exact hg
    exact e
  have hgen : ν.base (hl.base _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec) = g.base _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec := by rw [← Scheme.Hom.comp_apply, hh]
  have hy : (ν ∣_ (ρ ⁻¹ᵁ UB)).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint hl hhW) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg := by
    apply Subtype.ext
    rw [morphismRestrict_base_coe]
    exact hgen
  have hoff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.map_genericPointOfSpec_not_mem_support X Vp χ L γ hχ j hj h
  have hw1 : ν.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint hl hhW).1 ∈ K.support.compl := by
    show ν.base (hl.base _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec) ∉ K.support
    rw [hgen]; exact fun hm => hoff (hK hm)
  have hsurj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.stalkMap_surjective_of_isIso_restrict ν K.support.compl hiso (ρ ⁻¹ᵁ UB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint hl hhW) hw1
  have hRW := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isRealizedPoint_of_factor ν (ρ ⁻¹ᵁ UB) MV MW hpk.2 hl g hh hg hhW hR hsurj hy
  exact ⟨MW.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint hl hhW), ⟨_, rfl⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isCentre_imageOfClosedPoint MW hl hhW hRW⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.realized_point_norm_lt_one (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointNormLtOne.{u} p := by
  intro sB Bs s X ρ hOv hCl K W ν hbl hK hcrs UB _ _ _ Kf _ _ _ MB MV MW B hpk O _ _ _ Vp _ hAC hSF χ L γ hχ j hj hz
    P hreal
  obtain ⟨h, hR⟩ := hreal
  have : IsDomain (WittVector p O ⧸ Ideal.span {P.ξ}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) P.dist
  have : IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp P.ξ P.dist
  set e := Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq h).toRingHom) with hedef
  set g := e ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j with hgdef
  have hcl : IsClopen ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V) := hpk.1.1.preimage ρ.base.hom.continuous
  have hz' : ∃ z, g.base z ∈ ρ ⁻¹ᵁ UB := by
    obtain ⟨z, hz⟩ := hz
    obtain ⟨z', hz'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.spec_map_ringEquiv_surjective (Ideal.quotEquivOfEq h) z
    refine ⟨z', ?_⟩
    rw [hgdef, Scheme.Hom.comp_apply, hz']; exact hz
  have hg : g ⁻¹ᵁ (ρ ⁻¹ᵁ UB) = ⊤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.preimage_eq_top_of_isClopen g _ hcl hz'
  obtain ⟨xj, -, hxj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.exists_closedPoint_map_mem_support Vp χ X.π hχ.2.2.2.2.1 j hj
  have hcpZ : g.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec _) ∈ X.π.support := by
    obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.spec_map_ringEquiv_surjective (Ideal.quotEquivOfEq h) xj
    have hsp : z ⤳ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec (WittVector p O ⧸ Ideal.span {P.ξ}) := IsLocalRing.specializes_closedPoint z
    have hsp2 := (hsp.map e.base.hom.continuous).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base.hom.continuous
    rw [hz] at hsp2
    rw [hgdef, Scheme.Hom.comp_apply]
    exact hsp2.mem_closed X.π.support.isClosed hxj
  set x0 := (ρ ∣_ UB).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg) with hx0
  have hx0Z : x0 ∈ (Bs.X.π.comap UB.ι).support := by
    have ee : UB.ι.base x0 = ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg).1 := morphismRestrict_base_coe ρ UB _
    rw [Scheme.IdealSheafData.support_comap]
    have h2 : g.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec _) ∈ (Bs.X.π.comap ρ).support := by rw [← hOv.2.1]; exact hcpZ
    rw [Scheme.IdealSheafData.support_comap] at h2
    have h3 : ρ.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg).1 ∈ Bs.X.π.support := h2
    rw [← ee] at h3
    exact h3
  have hc0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (MB.point x0) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isCentre_map_of_compatible MB MV (ρ ∣_ UB) hpk.1.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg) P (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isCentre_imageOfClosedPoint MV g hg hR)
  have hX : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.X = MB.pointSpace := hpk.1.2.2.1
  have hπ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π = MB.idealOfSheaf (Bs.X.π.comap UB.ι) := hpk.1.2.2.2.1
  obtain ⟨-, m, hm⟩ := B.snc (MB.point x0) (by rw [show B.F.X = MB.pointSpace from hpk.1.2.2.1]; exact ⟨_, rfl⟩)
  have hm' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower.levelZero B).F.π (MB.point x0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (MB.point x0) {m} := hm
  rw [hπ] at hm'
  have hmI : m ∈ MB.idealOfSheaf (Bs.X.π.comap UB.ι) (MB.point x0) := by
    rw [hm']; exact Submodule.subset_span rfl
  have hmR : m ∈ MB.point x0 := by
    obtain ⟨x', hx', hf⟩ := hmI
    refine Submodule.span_induction (p := fun y _ => y ∈ MB.point x0) ?_ (zero_mem _) (fun _ _ _ _ ha hb => add_mem ha hb)
      (fun r _ _ hb => mul_mem r.2 hb) hf
    intro y hy
    simp only [Set.mem_iUnion, Set.mem_image] at hy
    obtain ⟨U, hxU, a, -, rfl⟩ := hy
    rw [← hx']
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.mem_point MB).2 ⟨_, rfl⟩
  have hmnu : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (MB.point x0) m := by
    rintro ⟨-, hm0, hminv⟩
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.notMemSupportOfOneMemIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf UB MB _ x0 _ hx0Z
    rw [hm', show (1 : Kf) = m⁻¹ * m from (inv_mul_cancel₀ hm0).symm]
    exact Submodule.smul_mem _ (⟨m⁻¹, hminv⟩ : MB.point x0) (Submodule.subset_span rfl)
  have hvm : P.seminorm m < 1 := ((hc0.2 m hmR).2).2 hmnu
  refine lt_of_le_of_lt (Real.sSup_le ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_nonneg P m)) hvm
  rintro t ⟨R, hRX, hRc, f, hf, rfl⟩
  rw [hX] at hRX
  obtain ⟨x, rfl⟩ := hRX
  obtain rfl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isCentre_unique P MB x x0 hRc hc0
  rw [hπ, hm'] at hf
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
  show P.seminorm ((a : Kf) * m) ≤ P.seminorm m
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_mul P (hc0.1 a.2) (hc0.1 hmR)]
  exact mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_nonneg P _) (hc0.2 a a.2).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_realizing_untilt_point_of_center_and_norm (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointInSupport.{u} p) (hCB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointHasCenterInTowerBase.{u} p) (hCW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointHasCenterOnBlowup.{u} p)
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizedPointNormLtOne.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsRealizingUntiltPoint.{u} p := by
  intro sB Bs s X ρ hOv hCl K W ν hbl hK hcrs UB _ _ _ Kf _ _ _ MB MV MW B hpk O _ _ _ Vp _ hAC hSF χ L γ hχ j hj hz
  have : IsDomain (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hj.2
  set g := Spec.map (CommRingCat.ofHom (Ideal.quotEquivOfEq (rfl : Ideal.span {j (χ.C.equation p)} = _)).toRingHom) ≫
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j with hgdef
  have hgeq : g = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by rw [hgdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.spec_map_quotEquivOfEq_rfl, Category.id_comp]
  have hcl : IsClopen ((ρ ⁻¹ᵁ UB : X.V.Opens) : Set X.V) := hpk.1.1.preimage ρ.base.hom.continuous
  have hg : g ⁻¹ᵁ (ρ ⁻¹ᵁ UB) = ⊤ := by
    rw [hgeq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.preimage_eq_top_of_isClopen _ _ hcl hz
  let P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.realizedUntiltPoint MV Vp g hj.2 hg
  have hreal : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedChart MV P χ j := ⟨rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isRealizedPoint_realizedUntiltPoint hj.2 hg⟩
  have h1 := hS sB Bs s X ρ hOv hCl K W ν hbl hK hcrs UB Kf MB MV MW B hpk O Vp hAC hSF χ L γ hχ j hj hz P hreal
  have h2 := hCB sB Bs s X ρ hOv hCl K W ν hbl hK hcrs UB Kf MB MV MW B hpk O Vp hAC hSF χ L γ hχ j hj hz P hreal
  have h3 := hCW sB Bs s X ρ hOv hCl K W ν hbl hK hcrs UB Kf MB MV MW B hpk O Vp hAC hSF χ L γ hχ j hj hz P hreal
  have h4 := hN sB Bs s X ρ hOv hCl K W ν hbl hK hcrs UB Kf MB MV MW B hpk O Vp hAC hSF χ L γ hχ j hj hz P hreal
  exact ⟨P, hreal, ⟨h1.1, h1.2, h3, h4⟩, ⟨h1.1, h1.2, h2, h4⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_realizing_untilt_point (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.ExistsRealizingUntiltPoint.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.exists_realizing_untilt_point_of_center_and_norm p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.realized_point_in_support p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.realized_point_has_center_in_tower_base p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.realized_point_has_center_on_blowup p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.realized_point_norm_lt_one p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovesOverBase.RealizingUntiltPoints
