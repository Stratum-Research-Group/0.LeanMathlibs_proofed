import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ValuationRingAtGenericPoint
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ImageOfClosedPoint
open AlgebraicGeometry CategoryTheory

set_option linter.overlappingInstances false

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isUnit_germ_iff_not_mem_asIdeal {R : Type u} [CommRing R] (x : Spec (CommRingCat.of R)) (r : R) :
    IsUnit ((Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) ↔
      r ∉ (x : PrimeSpectrum R).asIdeal :=
  (Scheme.mem_basicOpen_top _ _ x).symm.trans (by rw [basicOpen_eq_of_affine]; rfl)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec (R : Type u) [CommRing R] [IsLocalRing R] : Spec (CommRingCat.of R) := IsLocalRing.closedPoint R

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isUnit_iff_isUnit_germ_closedPointOfSpec {R : Type u} [CommRing R] [IsLocalRing R] (r : R) :
    IsUnit r ↔ IsUnit ((Spec (CommRingCat.of R)).presheaf.germ ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec R) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) :=
  IsLocalRing.notMem_maximalIdeal.symm.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isUnit_germ_iff_not_mem_asIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec R) r).symm

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
variable {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPoint_map_mem {ξ : WittVector p O} [IsLocalRing (WittVector p O ⧸ Ideal.span {ξ})]
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X) (hg : g ⁻¹ᵁ Uc = ⊤) :
    g.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec _) ∈ Uc :=
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec _ ∈ g ⁻¹ᵁ Uc by rw [hg]; trivial

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint {ξ : WittVector p O} [IsLocalRing (WittVector p O ⧸ Ideal.span {ξ})]
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X) (hg : g ⁻¹ᵁ Uc = ⊤) : (Uc : Scheme.{u}) :=
  ⟨g.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec _), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPoint_map_mem g hg⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.preimage_eq_top_of_closedPoint_mem {ξ : WittVector p O} [IsLocalRing (WittVector p O ⧸ Ideal.span {ξ})]
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X) (V : X.Opens)
    (hV : g.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec _) ∈ V) : g ⁻¹ᵁ V = ⊤ :=
  eq_top_iff.2 fun x _ => (IsLocalRing.specializes_closedPoint x).mem_open (g ⁻¹ᵁ V).2 hV

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.exists_residue_of_section_at_imageOfClosedPoint {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X)
    [IsDomain (WittVector p O ⧸ Ideal.span {P.ξ})] [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (hg : g ⁻¹ᵁ Uc = ⊤) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P g) (V : (Uc : Scheme.{u}).Opens) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg ∈ V)
    (a : Γ((Uc : Scheme.{u}), V)) :
    ∃ (hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M V (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hV) a ∈ P.R) (x : WittVector p O ⧸ Ideal.span {P.ξ}),
      P.η ⟨_, hmem⟩ = algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) x ∧
      (IsUnit x ↔ IsUnit (((Uc : Scheme.{u}).presheaf.germ V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg) hV).hom a)) := by
  set V' : X.Opens := Uc.ι ''ᵁ V with hV'def
  have hV'c : V' ≤ Uc := by rintro x ⟨z, _, rfl⟩; exact z.2
  have hV'top : g ⁻¹ᵁ V' = ⊤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.preimage_eq_top_of_closedPoint_mem g V' ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg, hV, rfl⟩
  have hpre : Uc.ι ⁻¹ᵁ V' = V := Scheme.Hom.preimage_image_eq _ _
  set res := (Uc : Scheme.{u}).presheaf.map (homOfLE hpre.le).op
  obtain ⟨a', ha'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ι_app_bijective_of_le V' hV'c).2 (res.hom a)
  have hy0V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg ∈ Uc.ι ⁻¹ᵁ V' := by rw [hpre]; exact hV
  have hgen' : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ V' := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hy0V'
  have hsa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M V' hgen' a' = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M V (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hV) a := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M _ hgen' ((Uc.ι.app V').hom a') = _
    rw [ha', _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField_map]
  obtain ⟨hmem, heta⟩ := hR.1 V' hV'c hV'top hgen' a'
  refine ⟨hsa ▸ hmem, (Scheme.ΓSpecIso _).hom.hom
    (((Spec _).presheaf.map (homOfLE hV'top.ge).op).hom ((g.app V').hom a')), ?_, ?_⟩
  · exact (congrArg P.η (Subtype.ext hsa.symm)).trans heta
  · set s := (g.app V').hom a'
    set tt := ((Spec _).presheaf.map (homOfLE hV'top.ge).op).hom s
    have e1 : (Scheme.ΓSpecIso _).inv.hom ((Scheme.ΓSpecIso _).hom.hom tt) = tt := Iso.hom_inv_id_apply _ _
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isUnit_iff_isUnit_germ_closedPointOfSpec ((Scheme.ΓSpecIso _).hom.hom tt)
    rw [e1] at h1
    rw [h1]
    have h2 := TopCat.Presheaf.germ_res_apply (Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ}))).presheaf
      (homOfLE hV'top.ge) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec _) trivial s
    rw [h2]
    have h3 := Scheme.Hom.germ_stalkMap_apply g V' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec _) (show g.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.closedPointOfSpec _) ∈ V' from ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg, hV, rfl⟩) a'
    rw [← h3, isUnit_map_iff]
    refine (isUnit_map_iff (Uc.ι.stalkMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg)).hom _).symm.trans ?_
    erw [Scheme.Hom.germ_stalkMap_apply, ha']
    have key := TopCat.Presheaf.germ_res_apply (Uc : Scheme.{u}).presheaf (homOfLE hpre.le) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg) hy0V' a
    erw [key]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.chartNorm_le_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (y : WittVector p O ⧸ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp ξ y ≤ 1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.1 x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_section_at_imageOfClosedPoint {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X)
    [IsDomain (WittVector p O ⧸ Ideal.span {P.ξ})] [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (hg : g ⁻¹ᵁ Uc = ⊤) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P g) (V : (Uc : Scheme.{u}).Opens) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg ∈ V)
    (a : Γ((Uc : Scheme.{u}), V)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M V (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hV) a ∈ P.R ∧ P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M V (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hV) a) ≤ 1 ∧
      (P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M V (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hV) a) < 1 ↔
        ¬ IsUnit (((Uc : Scheme.{u}).presheaf.germ V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg) hV).hom a)) := by
  obtain ⟨hmem, x, hx, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.exists_residue_of_section_at_imageOfClosedPoint M g hg hR V hV a
  have hCy := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp P.ξ P.dist
  have hv : P.seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M V (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hV) a) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm Vp P.ξ x : ℝ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm, dif_pos hmem, hx, hCy.2.2.2.2.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverUntiltPoints.untiltRingNorm_eq_quotientUntiltNorm]
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.chartNorm_le_one Vp P.ξ P.dist x
  refine ⟨hmem, ?_, ?_⟩
  · rw [hv]; exact_mod_cast hle
  · rw [hv, ← hu, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp P.ξ P.dist]
    constructor
    · intro h1 h2; rw [h2] at h1; exact lt_irrefl _ (by exact_mod_cast h1)
    · intro h1; exact_mod_cast lt_of_le_of_ne hle h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isCentre_imageOfClosedPoint {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X)
    [IsDomain (WittVector p O ⧸ Ideal.span {P.ξ})] [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (hg : g ⁻¹ᵁ Uc = ⊤) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg)) := by
  have key : ∀ f ∈ M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg), f ∈ P.R ∧ P.seminorm f ≤ 1 ∧ (P.seminorm f < 1 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfClosedPoint g hg)) f) := by
    intro f hf
    obtain ⟨t, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.mem_point M).1 hf
    obtain ⟨V, hV, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.stalkToField_germ]
    obtain ⟨h1, h2, h3⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuation_section_at_imageOfClosedPoint M g hg hR V hV a
    refine ⟨h1, h2, h3.trans ?_⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.stalkToField_germ M _ V hV]
    exact not_congr (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff M _).symm
  exact ⟨fun f hf => (key f hf).1, fun f hf => (key f hf).2⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ImageOfClosedPoint
