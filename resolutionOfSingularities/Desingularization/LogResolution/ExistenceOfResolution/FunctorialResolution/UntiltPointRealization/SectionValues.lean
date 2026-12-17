import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltTubes.TubePartnersAndJetRegions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.CentresOffIsoLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.CentreOfCompatibleMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.FractionsOfSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.SectionFractions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.StalkMapSurjectivity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ValuationRingAtGenericPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.SectionValues
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.germ_app_congr {A Z : Scheme.{u}} {f f' : A ⟶ Z} (e : f = f') (U : Z.Opens) (x : A) (hx : x ∈ f ⁻¹ᵁ U)
    (hx' : x ∈ f' ⁻¹ᵁ U) (t : Γ(Z, U)) :
    (A.presheaf.germ (f ⁻¹ᵁ U) x hx).hom ((f.app U).hom t) =
      (A.presheaf.germ (f' ⁻¹ᵁ U) x hx').hom ((f'.app U).hom t) := by
  subst e
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_congr {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {ξ : WittVector p O} {X : Scheme.{u}} {f f' : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X}
    (e : f = f') (U : X.Opens) (h : f ⁻¹ᵁ U = ⊤) (h' : f' ⁻¹ᵁ U = ⊤) (t : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp f U h t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp f' U h' t := by
  subst e
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_comp {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {ξ : WittVector p O} {W X : Scheme.{u}} (h : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ W)
    (ν : W ⟶ X) (U : X.Opens) (hU : (h ≫ ν) ⁻¹ᵁ U = ⊤) (t : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp h (ν ⁻¹ᵁ U) hU ((ν.app U).hom t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp (h ≫ ν) U hU t := rfl

section
variable {p : ℕ} [Fact p.Prime] {X W : Scheme.{u}} (ν : W ⟶ X) (UV : X.Opens) [IsIntegral UV] [IsIntegral (ν ⁻¹ᵁ UV)]
  {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UV (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ν ⁻¹ᵁ UV) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_pullback (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MV MW (ν ∣_ UV)) (U : X.Opens) (hgen : genericPoint UV ∈ UV.ι ⁻¹ᵁ U)
    (hgenW : genericPoint (ν ⁻¹ᵁ UV) ∈ (ν ⁻¹ᵁ UV).ι ⁻¹ᵁ (ν ⁻¹ᵁ U)) (a : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField MW (ν ⁻¹ᵁ U) hgenW ((ν.app U).hom a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField MV U hgen a := by
  set x' : (ν ⁻¹ᵁ UV : Scheme.{u}) := genericPoint (ν ⁻¹ᵁ UV)
  have E : (ν ∣_ UV) ≫ UV.ι = (ν ⁻¹ᵁ UV).ι ≫ ν := morphismRestrict_ι ν UV
  have hx1 : x' ∈ ((ν ∣_ UV) ≫ UV.ι) ⁻¹ᵁ U := by rw [E]; exact hgenW
  have hx2 : (ν ∣_ UV).base x' ∈ UV.ι ⁻¹ᵁ U := hx1
  have h1 := hC x' ((UV : Scheme.{u}).presheaf.germ (UV.ι ⁻¹ᵁ U) _ hx2 |>.hom ((UV.ι.app U).hom a))
  have h2 : MV.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField ((ν ∣_ UV).base x')).hom
      (((UV : Scheme.{u}).presheaf.germ (UV.ι ⁻¹ᵁ U) _ hx2).hom ((UV.ι.app U).hom a))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField MV U hgen a :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.stalkToField_germ MV _ (UV.ι ⁻¹ᵁ U) hx2 _
  rw [← h2, ← h1, Scheme.Hom.germ_stalkMap_apply]
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.stalkToField_germ MW x' ((ν ∣_ UV) ⁻¹ᵁ UV.ι ⁻¹ᵁ U) hx2 (((ν ∣_ UV).app (UV.ι ⁻¹ᵁ U)).hom ((UV.ι.app U).hom a))
  change MW.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x').hom _) = _ at h3
  rw [h3]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField
  simp only [RingHom.comp_apply]
  congr 1
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.germ_app_congr E U x' hx1 hgenW a).symm

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
  {X W : Scheme.{u}} (ν : W ⟶ X) (UV : X.Opens) [IsIntegral UV] [IsIntegral (ν ⁻¹ᵁ UV)]
  {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  (MV : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel UV (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) (MW : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (ν ⁻¹ᵁ UV) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isRealizedPoint_of_factor (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible MV MW (ν ∣_ UV)) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}
    [IsDomain (WittVector p O ⧸ Ideal.span {P.ξ})]
    (h : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ W)
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X) (hh : h ≫ ν = g) (hg : g ⁻¹ᵁ UV = ⊤)
    (hhW : h ⁻¹ᵁ (ν ⁻¹ᵁ UV) = ⊤) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint MV P g)
    (hsurj : Function.Surjective ((ν ∣_ UV).stalkMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint h hhW)).hom) (hy : (ν ∣_ UV).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint h hhW) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint MW P h := by
  have pull : ∀ (U' : X.Opens) (hU' : g ⁻¹ᵁ U' = ⊤), h ⁻¹ᵁ (ν ⁻¹ᵁ U') = ⊤ := fun U' hU' => by
    show (h ≫ ν) ⁻¹ᵁ U' = ⊤
    rw [hh]
    exact hU'
  have vals : ∀ (U' : X.Opens) (hU' : g ⁻¹ᵁ U' = ⊤) (t : Γ(X, U')),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp h (ν ⁻¹ᵁ U') (pull U' hU') ((ν.app U').hom t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U' hU' t := fun U' hU' t =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_comp Vp h ν U' (pull U' hU') t).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_congr Vp hh U' _ hU' t)
  refine ⟨fun U hUc hU hgen f => ?_, fun m hm => ?_⟩
  · have hw1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint h hhW ∈ (ν ⁻¹ᵁ UV).ι ⁻¹ᵁ U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem h U hU
    have hmemW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField MW U hgen f ∈ MW.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint h hhW) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.sectionsToField_mem_point MW hw1 _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.localRing_eq_of_stalkMap_surjective MV MW (ν ∣_ UV) hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint h hhW) hsurj, hy, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.valuationRing_eq_localRing_imageOfGenericPoint MV g hg hR] at hmemW
    refine ⟨hmemW, ?_⟩
    obtain ⟨U', hUc', hU', hgen', a, b, hb, hab⟩ := hR.2 _ hmemW
    have hgen'W : genericPoint (ν ⁻¹ᵁ UV) ∈ (ν ⁻¹ᵁ UV).ι ⁻¹ᵁ (ν ⁻¹ᵁ U') :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem (x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint h hhW) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem h _ (pull U' hU'))
    have hab' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField MW U hgen f * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField MW _ hgen'W ((ν.app U').hom b) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField MW _ hgen'W ((ν.app U').hom a) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_pullback ν UV MV MW hC U' hgen' hgen'W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_pullback ν UV MV MW hC U' hgen' hgen'W]
      exact hab
    have hcr := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_cross_mul MW Vp h hUc hU (pull U' hU') hgen hgen'W f 1 _ _ (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_one, mul_one]) hab'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_one, mul_one, vals U' hU' b, vals U' hU' a] at hcr
    obtain ⟨hmb, hetab⟩ := hR.1 U' hUc' hU' hgen' b
    obtain ⟨hma, hetaa⟩ := hR.1 U' hUc' hU' hgen' a
    have he := congrArg P.η (show (⟨_, hmemW⟩ : P.R) * ⟨_, hmb⟩ = ⟨_, hma⟩ from Subtype.ext hab)
    rw [map_mul, hetab, hetaa] at he
    exact mul_right_cancel₀ hb (he.trans hcr.symm)
  · obtain ⟨U', hUc', hU', hgen', a, b, hb, hab⟩ := hR.2 m hm
    have hgen'W : genericPoint (ν ⁻¹ᵁ UV) ∈ (ν ⁻¹ᵁ UV).ι ⁻¹ᵁ (ν ⁻¹ᵁ U') :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.SectionsIdeal.genericPoint_mem (x := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint h hhW) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem h _ (pull U' hU'))
    refine ⟨ν ⁻¹ᵁ U', fun x hx => hUc' hx, pull U' hU', hgen'W, (ν.app U').hom a, (ν.app U').hom b, ?_, ?_⟩
    · rw [vals U' hU' b]
      exact hb
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_pullback ν UV MV MW hC U' hgen' hgen'W, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionFraction_pullback ν UV MV MW hC U' hgen' hgen'W]
      exact hab

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.SectionValues
