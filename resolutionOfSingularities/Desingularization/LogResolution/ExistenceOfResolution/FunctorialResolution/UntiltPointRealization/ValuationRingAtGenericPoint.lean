import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ValuationRingAtGenericPoint
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
variable {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationRing_eq_localRing_imageOfGenericPoint {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X)
    [IsDomain (WittVector p O ⧸ Ideal.span {P.ξ})] (hg : g ⁻¹ᵁ Uc = ⊤) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P g) :
    P.R = M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) := by
  ext m
  constructor
  · intro hm
    obtain ⟨U, hUc, hU, hgen, a, b, hb, h⟩ := hR.2 m hm
    have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg ∈ Uc.ι ⁻¹ᵁ U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem g U hU
    have ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen a ∈ M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField_mem_point M hx ((Uc.ι.app U).hom a)
    obtain ⟨w, hw⟩ := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_ne_zero_iff_isUnit_germ_imageOfGenericPoint Vp g hg U hU b).1 hb).exists_right_inv
    have hw0 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg)) hw
    rw [map_mul, map_one] at hw0
    have hw' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b * _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) w = 1 := by
      rw [show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hx) ((Uc.ι.app U).hom b) from rfl,
        ← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.stalkToField_germ M _ _ hx]
      exact hw0
    have hb0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b ≠ 0 := left_ne_zero_of_mul_eq_one hw'
    have hinv : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b)⁻¹ ∈ M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.mem_point M).2 ⟨w, (eq_inv_of_mul_eq_one_right hw').symm ▸ rfl⟩
    have e : m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen a * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M U hgen b)⁻¹ := by rw [← h, mul_inv_cancel_right₀ hb0]
    rw [e]; exact mul_mem ha hinv
  · intro hr
    have : IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp P.ξ P.dist
    let cp : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) := IsLocalRing.closedPoint _
    have htop : ∀ V : X.Opens, g.base cp ∈ V → g ⁻¹ᵁ V = ⊤ := fun V hV =>
      eq_top_iff.2 fun x _ => (IsLocalRing.specializes_closedPoint x).mem_open (g ⁻¹ᵁ V).2 hV
    have hcp : g.base cp ∈ Uc := show cp ∈ g ⁻¹ᵁ Uc by rw [hg]; trivial
    let y0 : (Uc : Scheme.{u}) := ⟨g.base cp, hcp⟩
    obtain ⟨_, ⟨V, hV, rfl⟩, hy0V, -⟩ :=
      (Uc : Scheme.{u}).isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y0) isOpen_univ
    set V' : X.Opens := Uc.ι ''ᵁ V with hV'def
    have hV'c : V' ≤ Uc := by
      rintro x ⟨z, _, rfl⟩; exact z.2
    have hV'top : g ⁻¹ᵁ V' = ⊤ := htop V' ⟨y0, hy0V, rfl⟩
    have hpre : Uc.ι ⁻¹ᵁ V' = V := Scheme.Hom.preimage_image_eq _ _
    have hy1V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg ∈ V := by
      have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg ∈ Uc.ι ⁻¹ᵁ V' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem g V' hV'top
      rwa [hpre] at this
    have hVa : IsAffineOpen V := hV
    have e : hVa.fromSpec (hVa.primeIdealOf ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg, hy1V⟩) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg := hVa.fromSpec_primeIdealOf ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg, hy1V⟩
    rw [← e] at hr
    obtain ⟨a, b, hbp, hab⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.exists_not_mem_mul_eq_of_mem_point_fromSpec M hVa _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.fromSpec_mem hVa _) hr
    have hL := hVa.isLocalization_stalk' (hVa.primeIdealOf ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg, hy1V⟩) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.fromSpec_mem hVa _)
    have hbu0 := hL.toIsLocalizationMap.map_units ⟨b, hbp⟩
    have hbu : IsUnit (((Uc : Scheme.{u}).presheaf.germ V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) hy1V).hom b) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isUnit_germ_of_eq _ _ _ _ e hbu0
    set res := (Uc : Scheme.{u}).presheaf.map (homOfLE hpre.le).op
    obtain ⟨a', ha'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ι_app_bijective_of_le V' hV'c).2 (res.hom a)
    obtain ⟨b', hb'⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ι_app_bijective_of_le V' hV'c).2 (res.hom b)
    have hy1V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg ∈ Uc.ι ⁻¹ᵁ V' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem g V' hV'top
    have hgen' : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ V' := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hy1V'
    have hsa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M V' hgen' a' = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M V (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hy1V) a := by
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M _ hgen' ((Uc.ι.app V').hom a') = _
      rw [ha', _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField_map]
    have hsb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M V' hgen' b' = _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M V (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem hy1V) b := by
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField M _ hgen' ((Uc.ι.app V').hom b') = _
      rw [hb', _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField_map]
    have hvb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g V' hV'top b' ≠ 0 := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_ne_zero_iff_isUnit_germ_imageOfGenericPoint Vp g hg V' hV'top b', hb']
      have key := TopCat.Presheaf.germ_res_apply (Uc : Scheme.{u}).presheaf (homOfLE hpre.le) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) hy1V' b
      erw [key]; exact hbu
    obtain ⟨hmemb, hetab⟩ := hR.1 V' hV'c hV'top hgen' b'
    obtain ⟨hmema, -⟩ := hR.1 V' hV'c hV'top hgen' a'
    have hIsU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M V' hgen' b') := by
      by_contra hn
      exact hvb (hetab ▸ (P.ker ⟨_, hmemb⟩).2 hn)
    obtain ⟨-, hne, hinv⟩ := hIsU
    rw [← hsa, ← hsb] at hab
    have em : m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M V' hgen' a' * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M V' hgen' b')⁻¹ := by rw [← hab, mul_inv_cancel_right₀ hne]
    rw [em]; exact mul_mem hmema hinv
end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ValuationRingAtGenericPoint
