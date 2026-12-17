import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.RefinementConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.essFiniteType_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
    (hf : f.EssFiniteType) (hg : g.EssFiniteType) : (g.comp f).EssFiniteType := by
  exact RingHom.EssFiniteType.comp hf hg

section

variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' : Type u) [CommRing S''] [Algebra χ.S S''] [Algebra.Etale χ.S S'']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart χ.n S'' where
  xs := χ.C.xs
  τ := (algebraMap χ.S S'').comp χ.C.τ
  etale := RingHom.FormallyEtale.comp χ.C.etale (RingHom.formallyEtale_algebraMap.2 inferInstance)
  eft := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.essFiniteType_comp _ _ χ.C.eft (RingHom.essFiniteType_algebraMap.2 inferInstance)
  α := χ.C.α
  α_pos := χ.C.α_pos
  α_zero := χ.C.α_zero
  g := algebraMap χ.S S'' χ.C.g

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_coord (i : Fin χ.n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').coord i = algebraMap χ.S S'' (χ.C.coord i) := by
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p = algebraMap χ.S S'' (χ.C.equation p) := by
  show (p : S'') - (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').coord i ^ χ.C.α i) * algebraMap χ.S S'' χ.C.g = _
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_coord, map_sub, map_natCast, map_mul, map_prod, map_pow]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_span : Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p} = (Ideal.span {χ.C.equation p}).map (algebraMap χ.S S'') := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_defining, Ideal.map_span, Set.image_singleton]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p}) :=
  Ideal.quotientMap _ (algebraMap χ.S S'') (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_span]; exact Ideal.le_comap_map)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleModPMap : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) :=
  Ideal.quotientMap _ (algebraMap χ.S S'') (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.subset_span rfl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_quotientMap_of_etale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B] (I : Ideal A)
    (J : Ideal B) (hJ : J = I.map (algebraMap A B)) (h : I ≤ J.comap (algebraMap A B)) :
    (Ideal.quotientMap J (algebraMap A B) h).Etale := by
  subst hJ
  let _ := (Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B) h).toAlgebra
  have e : TensorProduct A (A ⧸ I) B ≃ₐ[A ⧸ I] B ⧸ I.map (algebraMap A B) :=
    AlgEquiv.ofRingEquiv (f := ((Algebra.TensorProduct.comm A (A ⧸ I) B).trans
        ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm.restrictScalars A)).toRingEquiv) (by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [Algebra.TensorProduct.algebraMap_apply, RingHom.algebraMap_toAlgebra, Ideal.quotientMap_mk]
      rw [Algebra.smul_def, mul_one]
      rfl)
  have : Algebra.Etale (A ⧸ I) (TensorProduct A (A ⧸ I) B) := Algebra.Etale.baseChange A B (A ⧸ I)
  exact Algebra.Etale.of_equiv e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_etaleQuotientMap : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'' (p := p)).Etale := by
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_quotientMap_of_etale _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData_span χ S'') _

end

section

variable {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (S'' : Type u) [CommRing S''] [Algebra χ.S S''] [Algebra.Etale χ.S S'']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_etaleModPMap : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleModPMap χ S'' (p := p)).Etale := by
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_quotientMap_of_etale _ _ (by rw [Ideal.map_span, Set.image_singleton, map_natCast]) _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p where
  n := χ.n
  S := S''
  instCommRingChartRing := inferInstance
  C := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S''
  c := Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'')) ≫ χ.c
  et := by
    have : Etale (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'' (p := p)))) :=
      HasRingHomProperty.Spec_iff.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etale_etaleQuotientMap χ S'')
    have := χ.et
    infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map {R T : Type u} [CommRing R] [CommRing T] (φ : R →+* T) (r : R) :
    (Spec.map (CommRingCat.ofHom φ)).base ⁻¹'
        (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of R)).inv r} =
      (Spec (CommRingCat.of T)).zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of T)).inv (φ r)} := by
  have h := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
  have h2 : ((CommRingCat.ofHom φ) ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).inv).hom r =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom φ))).hom r := by
    rw [h]
  have h3 := Scheme.preimage_zeroLocus (Spec.map (CommRingCat.ofHom φ)) (U := ⊤)
    {(Scheme.ΓSpecIso (CommRingCat.of R)).inv r}
  rw [Set.image_singleton] at h3
  refine h3.trans ?_
  congr 2
  exact h2.symm

private lemma iso_hom_inv {A B : CommRingCat.{u}} (e : A ≅ B) (b : B) : e.hom.hom (e.inv.hom b) = b := by
  change (e.inv ≫ e.hom).hom b = b
  rw [e.inv_hom_id]
  rfl

private lemma iso_hom_injective {A B : CommRingCat.{u}} (e : A ≅ B) : Function.Injective e.hom.hom := by
  intro x y hxy
  have h := congrArg e.inv.hom hxy
  change (e.hom ≫ e.inv).hom x = (e.hom ≫ e.inv).hom y at h
  rwa [e.hom_inv_id] at h

private lemma image_span_singleton {A B : CommRingCat.{u}} (e : A ≅ B) (a : A) :
    e.hom.hom '' (Ideal.span {a} : Set A) = (Ideal.span {e.hom.hom a} : Set B) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, ⟨c, rfl⟩, rfl⟩
    exact ⟨e.hom.hom c, map_mul _ _ _⟩
  · rintro ⟨c, rfl⟩
    refine ⟨a * e.inv.hom c, ⟨_, rfl⟩, ?_⟩
    rw [map_mul, iso_hom_inv]

private lemma eq_ofIdealTop {X : Scheme.{u}} [IsAffine X] (J : X.IdealSheafData) :
    J = Scheme.IdealSheafData.ofIdealTop (J.ideal ⟨⊤, isAffineOpen_top X⟩) :=
  Scheme.IdealSheafData.ext_of_isAffine (by
    rw [Scheme.IdealSheafData.ofIdealTop_ideal]
    simp)

private lemma ofIdealTop_ideal_top {X : Scheme.{u}} (A : Ideal Γ(X, ⊤)) (h : IsAffineOpen (⊤ : X.Opens)) :
    (Scheme.IdealSheafData.ofIdealTop A).ideal ⟨⊤, h⟩ = A := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  simp

private lemma le_of_ideal_top {X : Scheme.{u}} [IsAffine X] {J K : X.IdealSheafData}
    (h : J.ideal ⟨⊤, isAffineOpen_top X⟩ ≤ K.ideal ⟨⊤, isAffineOpen_top X⟩) : J ≤ K := by
  refine Scheme.IdealSheafData.le_def.2 fun U => ?_
  rw [eq_ofIdealTop J, eq_ofIdealTop K, Scheme.IdealSheafData.ofIdealTop_ideal,
    Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.map_mono h

private lemma map_ideal_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y) (I : X.IdealSheafData) :
    (I.map f).ideal ⟨⊤, isAffineOpen_top Y⟩ = Ideal.comap f.appTop.hom (I.ideal ⟨⊤, isAffineOpen_top X⟩) := by
  rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply]
  change RingHom.ker (f.appTop ≫ I.subschemeι.app ⊤).hom = _
  rw [I.subschemeι_app ⟨⊤, isAffineOpen_top X⟩]
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  rw [← RingHom.comap_ker, RingHom.ker_comp_of_injective _
    (show Function.Injective (I.subschemeObjIso _).inv.hom from iso_hom_injective (I.subschemeObjIso _).symm),
    Ideal.mk_ker]

private lemma comap_ideal_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y) (I : Y.IdealSheafData) :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.map f.appTop.hom (I.ideal ⟨⊤, isAffineOpen_top Y⟩) := by
  apply le_antisymm
  · have h1 : I.comap f ≤ Scheme.IdealSheafData.ofIdealTop
        (Ideal.map f.appTop.hom (I.ideal ⟨⊤, isAffineOpen_top Y⟩)) := by
      refine (Scheme.IdealSheafData.map_gc f).le_iff_le.2 (le_of_ideal_top ?_)
      rw [map_ideal_top, ofIdealTop_ideal_top]
      exact Ideal.le_comap_map
    have h2 := Scheme.IdealSheafData.le_def.1 h1 ⟨⊤, isAffineOpen_top X⟩
    rwa [ofIdealTop_ideal_top] at h2
  · rw [Ideal.map_le_iff_le_comap, ← map_ideal_top]
    exact Scheme.IdealSheafData.le_def.1 ((Scheme.IdealSheafData.map_gc f).le_u_l I) ⟨⊤, isAffineOpen_top Y⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq {R T : Type u} [CommRing R] [CommRing T] (φ : R →+* T)
    (I : (Spec (CommRingCat.of R)).IdealSheafData) (r : R) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I = (Ideal.span {r} : Set R)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap (Spec.map (CommRingCat.ofHom φ))) = (Ideal.span {φ r} : Set T) := by
  have hT : (Spec.map (CommRingCat.ofHom φ)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) =
      (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom (φ r) := by
    have h0 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)
    have h2 : ((CommRingCat.ofHom φ) ≫ (Scheme.ΓSpecIso (CommRingCat.of T)).inv).hom r =
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec.map (CommRingCat.ofHom φ)).appTop).hom r := by
      rw [h0]
    exact h2.symm
  have hI : I.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r} := by
    apply SetLike.coe_injective
    apply Set.image_injective.2 (iso_hom_injective (Scheme.ΓSpecIso (CommRingCat.of R)))
    have h3 := image_span_singleton (Scheme.ΓSpecIso (CommRingCat.of R))
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
    rw [iso_hom_inv] at h3
    exact h.trans h3.symm
  have hJ : (I.comap (Spec.map (CommRingCat.ofHom φ))).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom (φ r)} := by
    rw [comap_ideal_top, hI]
    simp only [Ideal.map_span, Set.image_singleton, hT]
  have h4 := image_span_singleton (Scheme.ΓSpecIso (CommRingCat.of T))
    ((Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom (φ r))
  rw [iso_hom_inv] at h4
  exact (congrArg (fun J : Ideal Γ(Spec (CommRingCat.of T), ⊤) =>
    (Scheme.ΓSpecIso (CommRingCat.of T)).hom.hom '' (J : Set Γ(Spec (CommRingCat.of T), ⊤))) hJ).trans h4

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
