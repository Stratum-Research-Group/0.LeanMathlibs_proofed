import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ReesBlowupCharts.BlowupChartsOverAffineOpens
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.AffineChartImage
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupChartsAndQuasiExcellence

noncomputable def specIsoOfRingEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Spec (CommRingCat.of A) ≅ Spec (CommRingCat.of B) where
  hom := Spec.map (CommRingCat.ofHom (e.symm : B →+* A))
  inv := Spec.map (CommRingCat.ofHom (e : A →+* B))
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id, ← CommRingCat.ofHom_comp]
    congr 1
    ext x
    simp
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id, ← CommRingCat.ofHom_comp]
    congr 1
    ext x
    simp

theorem specIsoOfRingEquiv_hom {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (specIsoOfRingEquiv e).hom = Spec.map (CommRingCat.ofHom (e.symm : B →+* A)) := rfl

theorem specIsoOfRingEquiv_hom_comp {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (e : A ≃+* B) (φ : R →+* A) (ψ : R →+* B) (he : (e : A →+* B).comp φ = ψ) :
    (specIsoOfRingEquiv e).hom ≫ Spec.map (CommRingCat.ofHom ψ) = Spec.map (CommRingCat.ofHom φ) := by
  subst he
  rw [specIsoOfRingEquiv_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  ext x
  simp

theorem isoOpensRange_symm_trans_hom_comp {Y Z W X : Scheme.{u}} (f : Y ⟶ W) [IsOpenImmersion f]
    (π : W ⟶ X) (e : Y ≅ Z) (q : Z ⟶ X) (h : e.hom ≫ q = f ≫ π) :
    (f.isoOpensRange.symm ≪≫ e).hom ≫ q = f.opensRange.ι ≫ π := by
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, h, Scheme.Hom.isoOpensRange_inv_comp_assoc]

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts in
theorem hasBlowupChartsOverAffineOpens_of_reesChartRingEquiv (hE : ReesChartRingEquivBlowupChartSubalgebra.{u}) : HasBlowupChartsOverAffineOpensOfIsBlowup.{u} := by
  intro X W _ π J hb U
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (J.ideal U))
  have hg' : Ideal.span (Set.range g) = J.ideal U := hg
  obtain ⟨ιY, hιY, hrange, hcomm⟩ := exists_isOpenImmersion_affineBlowup hb U.2
  have hgI : ∀ i, g i ∈ J.ideal U := fun i => hg' ▸ Ideal.subset_span ⟨i, rfl⟩
  refine ⟨m, g, hg', fun i => (Desingularization.Blowup.affineBlowupChart (J.ideal U) ⟨g i, hgI i⟩ ≫ ιY).opensRange, ?_, ?_⟩
  · apply le_antisymm
    · refine iSup_le fun i => ?_
      dsimp only
      rw [Scheme.Hom.opensRange_comp]
      exact image_le_preimage_of_range_eq hrange _
    · intro x hx
      obtain ⟨a, ⟨i, rfl⟩, ha, hxa⟩ := exists_mem_image_chart_of_span_eq hrange (Set.range g) hg' x hx
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ?_⟩
      dsimp only
      rw [Scheme.Hom.opensRange_comp, ← Scheme.Hom.image_top_eq_opensRange]
      exact hxa
  · intro i
    obtain ⟨eR, he⟩ := hE _ (J.ideal U) m g hg' i (hgI i)
    refine ⟨(Desingularization.Blowup.affineBlowupChart (J.ideal U) ⟨g i, hgI i⟩ ≫ ιY).isoOpensRange.symm ≪≫
      specIsoOfRingEquiv eR, isoOpensRange_symm_trans_hom_comp _ π _ _ ?_⟩
    have h2 : Spec.map (CommRingCat.ofHom (Desingularization.Blowup.chartRingHom (J.ideal U) ⟨g i, hgI i⟩)) =
        Desingularization.Blowup.affineBlowupChart (J.ideal U) ⟨g i, hgI i⟩ ≫ Desingularization.Blowup.AffineBlowup.toSpec (J.ideal U) :=
      (Desingularization.Blowup.affineBlowupChart_comp_toSpec (J.ideal U) ⟨g i, hgI i⟩).symm
    have hcomm' : Desingularization.Blowup.AffineBlowup.toSpec (J.ideal U) ≫ U.2.fromSpec = ιY ≫ π := hcomm.symm
    rw [reassoc_of% (specIsoOfRingEquiv_hom_comp eR _ _ he), h2, Category.assoc, hcomm',
      Category.assoc]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupChartsAndQuasiExcellence
