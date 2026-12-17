import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjMapOfGradedHom

universe u

open CategoryTheory AlgebraicGeometry

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ}
  [GradedRing 𝒜] [GradedRing ℬ]
  (f : GradedRingHom 𝒜 ℬ)
  (hf : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
    (HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜)).toIdeal.radical)

theorem basicOpen_ι_comp_map (s : A) :
    (Proj.basicOpen ℬ (f s)).ι ≫ map f hf =
      (map f hf).resLE (Proj.basicOpen 𝒜 s) _ le_rfl ≫ (Proj.basicOpen 𝒜 s).ι := by
  exact ((Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.map f hf).resLE_comp_ι _).symm

theorem awayToSection_comp_appLE {i : ℕ} {s : A} (hs : s ∈ 𝒜 i) :
    Proj.awayToSection 𝒜 s ≫
        (map f hf).appLE (Proj.basicOpen 𝒜 s) (Proj.basicOpen ℬ (f s)) (le_refl (Proj.basicOpen ℬ (f s))) =
      CommRingCat.ofHom (HomogeneousLocalization.Away.map f s) ≫ Proj.awayToSection ℬ (f s) := by
  ext x
  apply Subtype.ext
  funext q
  have hq : Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf q.1 ∈ ProjectiveSpectrum.basicOpen 𝒜 s :=
    q.2
  have i1 : Ideal.IsPrime (q.1 : ProjectiveSpectrum ℬ).asHomogeneousIdeal.toIdeal := ProjectiveSpectrum.isPrime _
  show HomogeneousLocalization.localRingHom f
      (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjSpectrumComap.comap f hf q.1).asHomogeneousIdeal.toIdeal
      (q.1 : ProjectiveSpectrum ℬ).asHomogeneousIdeal.toIdeal rfl
      (((AlgebraicGeometry.Proj.awayToSection 𝒜 s).hom x).1 ⟨_, hq⟩) = _
  obtain ⟨x, rfl⟩ := HomogeneousLocalization.mk_surjective x
  apply HomogeneousLocalization.val_injective
  erw [HomogeneousLocalization.val_localRingHom]

theorem awayι_comp_map {i : ℕ} (hi : 0 < i) (s : A) (hs : s ∈ 𝒜 i) :
    Proj.awayι ℬ (f s) (f.map_mem hs) hi ≫ map f hf =
      Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s)) ≫ Proj.awayι 𝒜 s hs hi := by
  have key : (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.map f hf).resLE (AlgebraicGeometry.Proj.basicOpen 𝒜 s)
        (AlgebraicGeometry.Proj.basicOpen ℬ (f s))
        (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.map_preimage_basicOpen f hf s).ge ≫
          AlgebraicGeometry.Proj.basicOpenToSpec 𝒜 s =
      AlgebraicGeometry.Proj.basicOpenToSpec ℬ (f s) ≫
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s)) := by
    rw [AlgebraicGeometry.Proj.basicOpenToSpec, AlgebraicGeometry.Proj.basicOpenToSpec,
      ← AlgebraicGeometry.Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, Category.assoc,
      ← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_comp,
      Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.awayToSection_comp_appLE f hf hs]
  have e2 : (AlgebraicGeometry.Proj.basicOpenIsoSpec ℬ (f s) (f.map_mem hs) hi).inv ≫
        (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.map f hf).resLE (AlgebraicGeometry.Proj.basicOpen 𝒜 s)
          (AlgebraicGeometry.Proj.basicOpen ℬ (f s))
          (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.map_preimage_basicOpen f hf s).ge =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s)) ≫
        (AlgebraicGeometry.Proj.basicOpenIsoSpec 𝒜 s hs hi).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, AlgebraicGeometry.Proj.basicOpenIsoSpec_hom,
      AlgebraicGeometry.Proj.basicOpenIsoSpec_hom]
    exact key
  have e3 := congrArg (fun g => g ≫ (AlgebraicGeometry.Proj.basicOpen 𝒜 s).ι) e2
  simp only [Category.assoc] at e3
  rw [AlgebraicGeometry.Proj.awayι, AlgebraicGeometry.Proj.awayι, Category.assoc,
    Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap.basicOpen_ι_comp_map f hf s]
  exact e3

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure.ProjMap
