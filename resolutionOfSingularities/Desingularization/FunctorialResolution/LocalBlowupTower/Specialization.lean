import Desingularization.FunctorialResolution.LocalBlowupTower.PrincipalCharts
import Desingularization.FunctorialResolution.NormalizedTower.ExistenceOfNormalizedBlowups
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplementExtra
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.LocalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

theorem spec_ideal_comap_isoSpec (Y : Scheme.{u}) [IsAffine Y] (I : Ideal Γ(Y, ⊤)) :
    (specIdealSheafOfIdeal I).comap Y.isoSpec.hom = Scheme.IdealSheafData.ofIdealTop I := by
  have h := comap_spec_isoSpec (𝟙 Γ(Y, ⊤)) I
  rw [Spec.map_id, Category.id_comp, CommRingCat.hom_id, Ideal.map_id] at h
  rw [← h, Scheme.IdealSheafData.comap_inv_comap_hom]

theorem support_ofIdeal_top_antitone {X : Scheme.{u}} {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) {x : X}
    (hx : x ∈ (Scheme.IdealSheafData.ofIdealTop J).support) : x ∈ (Scheme.IdealSheafData.ofIdealTop I).support := by
  have hx' : x ∈ X.zeroLocus (J : Set Γ(X, ⊤)) := by
    rw [← Scheme.IdealSheafData.coe_support_ofIdealTop]; exact hx
  show x ∈ ((Scheme.IdealSheafData.ofIdealTop I).support : Set X)
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop]
  exact X.zeroLocus_mono (show (I : Set Γ(X, ⊤)) ⊆ J from h) hx'

theorem dense_compl_support_of_isNowhereDense {X : Scheme.{u}} (I : X.IdealSheafData) (h : IsNowhereDense (I.support : Set X)) :
    Dense ((I.support : Set X)ᶜ) := by
  have h' : interior (closure (I.support : Set X)) = ∅ := h
  exact interior_eq_empty_iff_dense_compl.mp
    (Set.eq_empty_of_subset_empty (h' ▸ interior_mono subset_closure))

theorem isDomain_of_iso {A B : CommRingCat.{u}} (f : A ⟶ B) [IsIso f] [IsDomain A] : IsDomain B := by
  exact Function.Injective.isDomain (asIso f).commRingCatIsoToRingEquiv.symm
    (asIso f).commRingCatIsoToRingEquiv.symm.injective

variable {A : Type u} [CommRing A]

theorem image_ofId_subset (T : Subalgebra A (FractionRing A)) (I : Ideal A) :
    Algebra.ofId A (FractionRing A) '' (I : Set A) ⊆ T := by
  rintro _ ⟨s, -, rfl⟩
  exact T.algebraMap_mem s

theorem map_algebraMap_eq_span_preimage (T : Subalgebra A (FractionRing A)) (I : Ideal A) :
    I.map (algebraMap A T) =
      Ideal.span (((↑) : T → FractionRing A) ⁻¹' (Algebra.ofId A (FractionRing A) '' (I : Set A))) := by
  rw [Ideal.map]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_preimage, SetLike.mem_coe, Algebra.ofId_apply, Subtype.ext_iff,
    Subalgebra.coe_algebraMap]

theorem ideal_map_eq_of_span (T : Subalgebra A (FractionRing A)) (I : Ideal A) (G : Set (FractionRing A))
    (hG : G ⊆ T) (h : Submodule.span T (Algebra.ofId A (FractionRing A) '' (I : Set A)) = Submodule.span T G) :
    I.map (algebraMap A T) = Ideal.span (((↑) : T → FractionRing A) ⁻¹' G) := by
  ext x
  rw [map_algebraMap_eq_span_preimage, ← mem_span_subalgebra_iff T _ (image_ofId_subset T I) x, h,
    mem_span_subalgebra_iff T G hG x]

theorem ideal_map_le_of_span (T : Subalgebra A (FractionRing A)) (I : Ideal A) (G : Set (FractionRing A))
    (hG : G ⊆ T) (h : ∀ s ∈ I, Algebra.ofId A (FractionRing A) s ∈ Submodule.span T G) :
    I.map (algebraMap A T) ≤ Ideal.span (((↑) : T → FractionRing A) ⁻¹' G) := by
  intro x hx
  rw [map_algebraMap_eq_span_preimage, ← mem_span_subalgebra_iff T _ (image_ofId_subset T I) x] at hx
  rw [← mem_span_subalgebra_iff T G hG x]
  exact Submodule.span_le.mpr (by rintro _ ⟨s, hs, rfl⟩; exact h s hs) hx

theorem principal_of_localization {Y : Scheme.{u}} {T : CommRingCat.{u}} (φ : Γ(Y, ⊤) ⟶ T) (Q : PrimeSpectrum T)
    {R' : CommRingCat.{u}} (g : Γ(Y, ⊤) ⟶ R') (ψ : Localization.AtPrime Q.asIdeal ≃+* R')
    (hψ : ∀ a, ψ (algebraMap T _ (φ.hom a)) = g.hom a) (I : Ideal Γ(Y, ⊤))
    {t : Localization.AtPrime Q.asIdeal} (ht : t ∈ nonZeroDivisors _)
    (hI : I.map ((algebraMap T (Localization.AtPrime Q.asIdeal)).comp φ.hom) = Ideal.span {t}) :
    ∃ t' ∈ nonZeroDivisors R', I.map g.hom = Ideal.span {t'} := by
  refine ⟨ψ t, IntegralClosurePowers.map_mem_nonZeroDivisors_of_ringEquiv ψ ht, ?_⟩
  have hg : g.hom = (ψ : Localization.AtPrime Q.asIdeal →+* R').comp
      ((algebraMap T (Localization.AtPrime Q.asIdeal)).comp φ.hom) := by
    ext a; exact (hψ a).symm
  rw [hg, ← Ideal.map_map, hI, Ideal.map_span, Set.image_singleton]
  rfl

theorem comap_le_of_specializes {Y : Scheme.{u}} [IsAffine Y] {T : CommRingCat.{u}} (φ : Γ(Y, ⊤) ⟶ T)
    (Q : PrimeSpectrum T) (y : Y) (h : Y.isoSpec.inv (Spec.map φ Q) ⤳ y) :
    Q.asIdeal.comap φ.hom ≤ ((isAffineOpen_top Y).primeIdealOf ⟨y, trivial⟩).asIdeal := by
  have hy : Y.isoSpec.inv ((isAffineOpen_top Y).primeIdealOf ⟨y, trivial⟩) = y := by
    have := (isAffineOpen_top Y).fromSpec_primeIdealOf ⟨y, trivial⟩
    rwa [IsAffineOpen.fromSpec_top] at this
  rw [← hy] at h
  have h' := (Y.isoSpec.inv.isOpenEmbedding.isInducing.specializes_iff).mp h
  exact (PrimeSpectrum.le_iff_specializes _ _).mpr h'

def toPrimeSpectrum {T : CommRingCat.{u}} (Q : Spec T) : PrimeSpectrum T := Q

theorem exists_stalk_equiv_of_chart (hCSt : ChartStalkLocalization.{u}) {X Y : Scheme.{u}} [IsAffine Y] {T : CommRingCat.{u}}
    (e : Spec T ⟶ X) [IsOpenImmersion e] (F : X ⟶ Y) (φ : Γ(Y, ⊤) ⟶ T) (h : e ≫ F = Spec.map φ ≫ Y.isoSpec.inv)
    (Q : Spec T) :
    ∃ ψ : Localization.AtPrime (toPrimeSpectrum Q).asIdeal ≃+* X.presheaf.stalk (e Q),
      ∀ a : Γ(Y, ⊤), ψ (algebraMap T _ (φ.hom a)) = (F.appTop ≫ X.presheaf.germ ⊤ (e Q) trivial).hom a := by
  exact hCSt X Y T e F φ h Q

end Desingularization.FunctorialResolution.LocalBlowupTower
