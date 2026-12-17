import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjComapStructureSheaf

universe u

open CategoryTheory

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap

set_option backward.isDefEq.respectTransparency.types false in
noncomputable def sheafedSpaceMap {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ)
    (hf : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
      (HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜)).toIdeal.radical) :
    AlgebraicGeometry.Proj.toSheafedSpace ℬ ⟶ AlgebraicGeometry.Proj.toSheafedSpace 𝒜 where
  hom :=
    { base := TopCat.ofHom <| Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf
      c := { app U := CommRingCat.ofHom <| Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.comapStructureSheaf f hf _ _ Set.Subset.rfl } }

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap

theorem Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.germ_map_sectionInBasicOpen {A B σ τ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
      (HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜)).toIdeal.radical)
    {p : ProjectiveSpectrum ℬ}
    (c : HomogeneousLocalization.NumDenSameDeg 𝒜
      (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf p).asHomogeneousIdeal.toIdeal.primeCompl) :
    (AlgebraicGeometry.Proj.toSheafedSpace ℬ).presheaf.germ _ p
        (AlgebraicGeometry.mem_basicOpen_den 𝒜 ((Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.sheafedSpaceMap f hf).hom.base p) c)
        ((Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.sheafedSpaceMap f hf).hom.c.app _
          (AlgebraicGeometry.sectionInBasicOpen 𝒜 (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf p) c)) =
      (AlgebraicGeometry.Proj.toSheafedSpace ℬ).presheaf.germ (ProjectiveSpectrum.basicOpen _ (f c.den)) p c.den_mem
        (AlgebraicGeometry.sectionInBasicOpen ℬ p (HomogeneousLocalization.NumDenSameDeg.map f le_rfl c)) := by
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.val_sectionInBasicOpen_apply {A σ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (p : ProjectiveSpectrum.top 𝒜)
    (c : HomogeneousLocalization.NumDenSameDeg 𝒜 p.asHomogeneousIdeal.toIdeal.primeCompl)
    (q : ProjectiveSpectrum.basicOpen 𝒜 c.den) :
    ((AlgebraicGeometry.sectionInBasicOpen 𝒜 p c).1 q).val = Localization.mk (c.num : A) ⟨(c.den : A), q.2⟩ := by
  rfl

theorem Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.localRingHom_comp_stalkIso {A B σ τ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
      (HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜)).toIdeal.radical)
    (p : ProjectiveSpectrum ℬ) :
    (AlgebraicGeometry.Proj.stalkIso 𝒜 (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf p)).hom ≫
        CommRingCat.ofHom (HomogeneousLocalization.localRingHom f _ _ rfl) ≫
          (AlgebraicGeometry.Proj.stalkIso ℬ p).inv =
      (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.sheafedSpaceMap f hf).hom.stalkMap p := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hxU
  erw [AlgebraicGeometry.PresheafedSpace.stalkMap_germ
    (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.sheafedSpaceMap f hf).hom U p hxU]
  simp only [← Category.assoc]
  refine (Iso.comp_inv_eq _).mpr ?_
  ext s
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  erw [AlgebraicGeometry.Proj.stalkIso'_germ, AlgebraicGeometry.Proj.stalkIso'_germ]
  rfl

noncomputable def Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.map {A B σ τ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
      (HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜)).toIdeal.radical) :
    AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜 :=
  { (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.sheafedSpaceMap f hf).hom with
    prop := fun p => by
      refine (congrArg (fun g => IsLocalHom (CommRingCat.Hom.hom g))
        (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.localRingHom_comp_stalkIso f hf p)).mp ?_
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
      have h1 := isLocalHom_of_iso (AlgebraicGeometry.Proj.stalkIso ℬ p).symm
      have h2 := isLocalHom_of_iso
        (AlgebraicGeometry.Proj.stalkIso 𝒜 (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf p))
      have i1 : Ideal.IsPrime (p : ProjectiveSpectrum ℬ).asHomogeneousIdeal.toIdeal := ProjectiveSpectrum.isPrime _
      have i2 : Ideal.IsPrime (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf p).asHomogeneousIdeal.toIdeal :=
        ProjectiveSpectrum.isPrime _
      apply +allowSynthFailures RingHom.isLocalHom_comp
      apply +allowSynthFailures RingHom.isLocalHom_comp
      all_goals first | exact h1 | exact h2 | skip
      constructor
      intro x hx
      rw [← HomogeneousLocalization.isUnit_iff_isUnit_val] at hx ⊢
      erw [HomogeneousLocalization.val_localRingHom] at hx
      exact (Localization.isLocalHom_localRingHom _ _ _ _).map_nonunit _ hx }

open AlgebraicGeometry in
theorem Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.map_preimage_basicOpen {A B σ τ : Type u}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
      (HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜)).toIdeal.radical)
    (s : A) :
    Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.map f hf ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 s =
      AlgebraicGeometry.Proj.basicOpen ℬ (f s) := by
  ext p
  rfl
