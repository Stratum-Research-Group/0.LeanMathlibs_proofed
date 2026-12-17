import Mathlib
import Desingularization.FunctorialResolution.AffineCharts.NormalizationOverCharts
import Desingularization.FunctorialResolution.AffineCharts.SectionsOverChartOpens
import Desingularization.FunctorialResolution.AffineCharts.ReesEvaluation
import Desingularization.FunctorialResolution.AffineCharts.ChartOpenBijectivity
import Desingularization.FunctorialResolution.TotalFractions.TotalFractionRings
import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.FunctorialResolution.NormalizationIsNormal.NormalityOfNormalization
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup Desingularization.FunctorialResolution.AffineCharts

noncomputable section

universe u

namespace Desingularization.FunctorialResolution

private lemma chartSections_nonempty_ringEquiv {A : Type u} [CommRing A] {m : ℕ} (c : Fin m → A) (i : Fin m) :
    Nonempty (Γ(affineBlowup (spanIdeal c), spanChartOpen c i) ≃+* chartSubalgebra c i) := by
  obtain ⟨e⟩ := nonempty_chartRing_ringEquiv_chartSubalgebra c i
  refine ⟨RingEquiv.trans ?_ e⟩
  unfold spanChartOpen
  exact ((affineBlowupChart (spanIdeal c) (spanGen c i)).appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv

private lemma chartSubalgebra_isLocallyNormal (h1 : Ingredients.TotalFractionRingArtinianReduced.{u})
    (h3 : Ingredients.NormalizationIsNormal.{u}) (k : Type u) [Field k]
    {A : Type u} [CommRing A] [_root_.IsReduced A] [Algebra k A] [Algebra.FiniteType k A] {m : ℕ} (c : Fin m → A) (i : Fin m) :
    IsLocallyNormal (integralClosure (chartSubalgebra c i) (FractionRing (Localization.Away (c i)))) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨_, hred, hnoeth, -⟩ := chartSubalgebra_reduced_noetherian_finiteType k c i
  haveI := hred
  haveI := hnoeth
  haveI := isFractionRing_chartSubalgebra h1 c i
  have h := isLocallyNormal_integralClosure_of_ringEquiv h3 (RingEquiv.refl (chartSubalgebra c i))
  exact IsLocallyNormal.of_ringEquiv
    (integralClosureAlgEquivFractionRing (chartSubalgebra c i) (FractionRing (Localization.Away (c i)))).symm.toRingEquiv h

private lemma chart_integralClosure_nonempty_iso (h1 : Ingredients.TotalFractionRingArtinianReduced.{u})
    {A : Type u} [CommRing A] [_root_.IsReduced A] [IsNoetherianRing A] {m : ℕ} (c : Fin m → A)
    (hs : ∃ s ∈ spanIdeal c, s ∈ nonZeroDivisors A) (i : Fin m) :
    letI := ((fractionRingToBlowup hs).app (spanChartOpen c i)).hom.toAlgebra
    Nonempty (CommRingCat.of (integralClosure Γ(affineBlowup (spanIdeal c), spanChartOpen c i)
        Γ(specFractionRing A, fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i)) ≅
      CommRingCat.of (integralClosure (chartSubalgebra c i) (FractionRing (Localization.Away (c i))))) := by
  letI := ((fractionRingToBlowup hs).app (spanChartOpen c i)).hom.toAlgebra
  obtain ⟨e⟩ := chartSections_nonempty_ringEquiv c i
  haveI := isFractionRing_sections_spanChartOpen h1 c hs i
  haveI := isFractionRing_chartSubalgebra h1 c i
  obtain ⟨E, -⟩ := exists_integralClosure_ringEquiv
    (S := Γ(specFractionRing A, fractionRingToBlowup hs ⁻¹ᵁ spanChartOpen c i))
    (S' := FractionRing (Localization.Away (c i))) e
  exact ⟨E.toCommRingCatIso⟩

theorem normalizedBlowup_affine_charts_of_finite_normalization (h1 : Desingularization.FunctorialResolution.Ingredients.TotalFractionRingArtinianReduced.{u}) (h2 : Desingularization.FunctorialResolution.Ingredients.NormalizationFinite.{u})
    (h3 : Desingularization.FunctorialResolution.Ingredients.NormalizationIsNormal.{u}) : Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupAffineCharts.{u} := by
  intro k _ _ A _ _ _ _ m c hnd
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨s, hsI, hsnz⟩ := exists_mem_nonZeroDivisors_of_isNowhereDense _ hnd
  have hs : ∃ s ∈ spanIdeal c, s ∈ nonZeroDivisors A := ⟨s, hsI, hsnz⟩
  haveI := quasiCompact_fractionRingToBlowup hs
  haveI := quasiSeparated_fractionRingToBlowup hs
  let f := fractionRingToBlowup hs
  let V : Fin m → (affineBlowup (spanIdeal c)).AffineZariskiSite := fun i => ⟨spanChartOpen c i, isAffineOpen_spanChartOpen c i⟩
  let e : ∀ i, _ := fun i => Classical.choice (chart_integralClosure_nonempty_iso h1 c hs i)
  let ι : ∀ i, Spec (CommRingCat.of (integralClosure (chartSubalgebra c i) (FractionRing (Localization.Away (c i))))) ⟶ f.normalization :=
    fun i => Spec.map (e i).hom ≫ f.normalizationOpenCover.f (V i)
  have hιo : ∀ i, IsOpenImmersion (ι i) := fun i => by
    exact @isOpenImmersion_spec_map_iso_comp _ _ _ (e i) (f.normalizationOpenCover.f (V i))
      (f.normalizationOpenCover.map_prop (V i))
  have hιr : ∀ i, Set.range (ι i) = (f.fromNormalization ⁻¹ᵁ spanChartOpen c i : Set f.normalization) := by
    intro i
    refine (range_spec_map_iso_comp (e i) (f.normalizationOpenCover.f (V i))).trans ?_
    have h := f.fromNormalization_preimage ⟨spanChartOpen c i, isAffineOpen_spanChartOpen c i⟩
    exact (congrArg (fun U : f.normalization.Opens => (U : Set f.normalization)) h).symm
  have hcov : ⋃ i, Set.range (ι i) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have hx : f.fromNormalization x ∈ (⨆ i, spanChartOpen c i) := by
      rw [iSup_spanChartOpen]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact Set.mem_iUnion.mpr ⟨i, (hιr i).symm ▸ hi⟩
  refine ⟨f.normalization, f.fromNormalization ≫ AffineBlowup.toSpec _, ?_, ι, hιo, hcov⟩
  refine ⟨affineBlowup (spanIdeal c), AffineBlowup.toSpec _, f.fromNormalization,
    isBlowupAlongIdealSheaf_affineBlowup_toSpec _, rfl, ?_, ?_, ?_⟩
  · refine isFinite_fromNormalization_of_cover f (fun i => spanChartOpen c i)
      (isAffineOpen_spanChartOpen c) (iSup_spanChartOpen c) fun i => ?_
    obtain ⟨eR⟩ := chartSections_nonempty_ringEquiv c i
    obtain ⟨_, hred, -, hft⟩ := chartSubalgebra_reduced_noetherian_finiteType k c i
    haveI := hred
    have hfin := finite_integralClosure_of_ringEquiv h2 k (R := chartSubalgebra c i) eR
    letI := (f.app (spanChartOpen c i)).hom.toAlgebra
    haveI := isFractionRing_sections_spanChartOpen h1 c hs i
    exact Module.Finite.equiv (integralClosureAlgEquivFractionRing _ _).symm.toLinearEquiv
  · intro x
    have hx : x ∈ ⋃ i, Set.range (ι i) := hcov ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact stalk_normal_of_mem_range (ι i) (chartSubalgebra_isLocallyNormal h1 h3 k c i) x hi
  · obtain ⟨t, htI, htnz, hcond⟩ := exists_nonZeroDivisor_conductor (h2 k A) (spanIdeal c) hs
    refine ⟨blowupChartOpen (spanIdeal c) t, dense_blowupChartOpen t htI htnz,
      isIso_fromNormalization_restrict f (isAffineOpen_blowupChartOpen t htI)
        (bijective_blowupChartOpen hs t htI htnz hcond), ?_⟩
    refine f.toNormalization.denseRange.mono ?_
    rintro _ ⟨y, rfl⟩
    change f.fromNormalization (f.toNormalization y) ∈ blowupChartOpen (spanIdeal c) t
    rw [← Scheme.Hom.comp_apply, f.toNormalization_fromNormalization]
    exact fractionRingToBlowup_mem_blowupChartOpen hs t htnz y

theorem normalizedBlowup_affine_charts : Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupAffineCharts.{u} := by
  exact normalizedBlowup_affine_charts_of_finite_normalization TotalFractions.total_fractions
    FiniteNormalization.finite_integralClosure_of_finiteType normalization_isNormal

end Desingularization.FunctorialResolution
