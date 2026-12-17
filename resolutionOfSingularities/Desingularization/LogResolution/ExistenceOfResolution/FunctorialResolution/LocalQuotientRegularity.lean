import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.UntiltPointsOnOtherCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.EmbeddedSetup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.Subschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.IndependenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.CentrePrimeInQuotient
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityOfChartLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ClosedSubschemeStalkMap
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrictTransformCharts.StrictTransformSubscheme
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalQuotientRegularity
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.isRegularLocalRing_localization_quotient_of_stalk {A : Type u} [CommRing A] (K : (Spec (CommRingCat.of A)).IdealSheafData) (z : K.subscheme)
    (y : PrimeSpectrum A) (hy : K.subschemeι z = y)
    (hreg : IsRegularLocalRing (K.subscheme.presheaf.stalk z)) :
    IsRegularLocalRing (Localization.AtPrime y.asIdeal ⧸
      (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec K)).map (algebraMap A (Localization.AtPrime y.asIdeal))) := by
  subst hy
  set y : PrimeSpectrum A := K.subschemeι z with hy
  have hsurj : Function.Surjective (K.subschemeι.stalkMap z).hom := K.subschemeι.stalkMap_surjective z
  have hker := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkMapKernel.ker_subschemeι_stalkMap_eq_map_germ K z (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A) trivial
  let e1 := RingHom.quotientKerEquivOfSurjective hsurj
  let e2 := (Spec.stalkIso (CommRingCat.of A) y).commRingCatIsoToRingEquiv
  have hgerm : ∀ s, e2 ((Spec (CommRingCat.of A)).presheaf.germ ⊤ y trivial s) =
      algebraMap A _ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom s) := by
    intro s
    have := congrArg (fun f => f.hom s) (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A) y)
    exact this
  have hmap : (RingHom.ker (K.subschemeι.stalkMap z).hom).map (e2 : _ →+* _) =
      (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec K)).map (algebraMap A (Localization.AtPrime y.asIdeal)) := by
    rw [hker, Ideal.map_map]
    change _ = Ideal.map _ (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (K.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A)))
    refine Eq.trans ?_ (Ideal.map_map _ _).symm
    congr 1
    ext s
    exact hgerm s
  let e3 := Ideal.quotientEquiv _ _ e2 hmap.symm
  exact IsRegularLocalRing.of_ringEquiv (e1.symm.trans e3)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.localQuotientRegularity {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalQuotientRegularity.{u} p := by
  intro E O _ _ _ Vp χ j hCh hT hJP hP
  obtain ⟨Tl, hTl, hTlP⟩ := hT
  set IC := E.I.comap χ.c with hIC
  let x : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ)) := (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j, hP⟩ : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))
  have hsupp : x ∈ (IC.support : Set _) := by
    refine (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ)) (by trivial)).mpr ?_
    rw [Scheme.mem_zeroLocus_iff]
    intro s hs
    have hmem : (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j :=
      hJP (Ideal.subset_span ⟨s, hs, rfl⟩)
    have h := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom s) x).mpr hmem
    rw [Scheme.mem_zeroLocus_iff] at h
    have hs' : (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).inv ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom s) = s :=
      (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom_inv_id_apply s
    exact h s (Set.mem_singleton_iff.mpr hs'.symm)
  obtain ⟨z, hz⟩ : x ∈ Set.range IC.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hsupp
  obtain ⟨k, hk, -, hke, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_subscheme_map_of_comap E.I χ.c IC rfl
  have := χ.et
  have : Etale k := hke inferInstance
  have : IsLocallyNoetherian E.EE := by have := E.lft; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian E.s
  have : IsLocallyNoetherian (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))) := by
    have := E.lft; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian (χ.c ≫ E.s)
  have : IsLocallyNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isLocallyNoetherian_subscheme E.I
  have : IsLocallyNoetherian IC.subscheme := _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.isLocallyNoetherian_subscheme IC
  have hkz : E.I.subschemeι (k z) = χ.c x := by
    rw [← Scheme.Hom.comp_apply, hk, Scheme.Hom.comp_apply, hz]
  have hoff : E.I.subschemeι (k z) ∉ E.EE.zeroLocus (U := ⊤) {E.T'} := by
    rw [hkz, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.zeroLocus_rootedElement_eq E]
    intro hmem
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.mem_zeroLocus_comp] at hmem
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom (χ.c.appTop E.boundaryFunction) = Ideal.Quotient.mk _ Tl := hTl
    change (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.ChartQuotient χ))).hom (χ.c.appTop E.boundaryFunction) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j at hmem
    rw [h2] at hmem
    exact hTlP (by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.comap_centrePrimeInQuotient χ j]; exact hmem)
  have hreg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isRegularLocalRing_stalk_of_etale k z (E.regOff (k z) hoff)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.isRegularLocalRing_localization_quotient_of_stalk IC z ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.centrePrimeInQuotient χ j, hP⟩ hz hreg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularParameters_of_localHeightBound {p : ℕ} [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularParametersOnCharts.LocalHeightBound.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPsiPositivity.ExistsIndependentGenerators.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularParameters_of_localQuotientRegularity_of_localHeightBound _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.localQuotientRegularity h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalQuotientRegularity
