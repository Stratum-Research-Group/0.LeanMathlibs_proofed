import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ClosedImmersionOfSurjectiveGradedMap
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ClosedImmersionOfSurjectiveGradedMapSupplement
universe u

open AlgebraicGeometry CategoryTheory

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.exists_mem_grade_map_eq_of_surjective {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜]
    [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) (n : ℕ) (y : B) (hy : y ∈ ℬ n) :
    ∃ x ∈ 𝒜 n, f x = y := by
  obtain ⟨x, rfl⟩ := hf y
  refine ⟨_, SetLike.coe_mem (DirectSum.decompose 𝒜 x n), ?_⟩
  rw [GradedRingHom.map_directSumDecompose 𝒜 ℬ f, DirectSum.decompose_of_mem_same ℬ hy]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.away_map_surjective_of_surjective {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜]
    [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) {i : ℕ} (s : A) (hs : s ∈ 𝒜 i) :
    Function.Surjective (HomogeneousLocalization.Away.map f s) := by
  intro y
  obtain ⟨n, b, hb, rfl⟩ := HomogeneousLocalization.Away.mk_surjective ℬ (f.map_mem hs) y
  obtain ⟨a, ha, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.exists_mem_grade_map_eq_of_surjective f hf _ b hb
  exact ⟨HomogeneousLocalization.Away.mk 𝒜 hs n a ha, HomogeneousLocalization.Away.map_mk f s hs n a ha⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.isClosedImmersion_projMap_of_surjective {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜]
    [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜))
    (hsurj : Function.Surjective f) : IsClosedImmersion (Proj.map f hf) := by
  refine IsZariskiLocalAtTarget.of_openCover (Proj.affineOpenCover 𝒜).openCover ?_
  intro k
  have hs : (k.2 : A) ∈ 𝒜 k.1 := k.2.2
  have hi : 0 < (k.1 : ℕ) := k.1.2
  have hsq : IsPullback (Proj.awayι ℬ (f k.2) (f.map_mem hs) hi)
      (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f (k.2 : A))))
      (Proj.map f hf) (Proj.awayι 𝒜 (k.2 : A) hs hi) := by
    refine (IsOpenImmersion.isPullback _ _ _ _ (Proj.awayι_comp_map f hf hi _ hs) ?_).flip
    rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen]
  have hg : IsClosedImmersion (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f (k.2 : A)))) :=
    IsClosedImmersion.spec_of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup.away_map_surjective_of_surjective f hsurj _ hs)
  have e := hsq.isoPullback_hom_snd
  change IsClosedImmersion (Limits.pullback.snd (Proj.map f hf) (Proj.awayι 𝒜 (k.2 : A) hs hi))
  rw [← Iso.inv_hom_id_assoc hsq.isoPullback (Limits.pullback.snd _ _), e]
  infer_instance

end

end Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ClosedImmersionOfSurjectiveGradedMapSupplement
