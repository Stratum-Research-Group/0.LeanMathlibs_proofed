import Desingularization.SemistableReduction.PolydiscInvariance.SubalgebraTransport
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def mapSpace (κ : K ≃ₐ[k] K') (W : Desingularization.LogRegularModels.Model k K) : Desingularization.LogRegularModels.Model k K' := {R' | mapSubalgebra κ.symm R' ∈ W}

def mapIdeal (κ : K ≃ₐ[k] K') (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K' := fun R' => (κ : K → K') '' J (mapSubalgebra κ.symm R')

variable (κ : K ≃ₐ[k] K')

theorem mapSubalgebra_mem_mapSpace_iff {W : Desingularization.LogRegularModels.Model k K} {R : Subalgebra k K} : mapSubalgebra κ R ∈ mapSpace κ W ↔ R ∈ W := by
  unfold mapSpace; rw [Set.mem_setOf_eq, mapSubalgebra_symm_mapSubalgebra]

theorem mapIdeal_mapSubalgebra (J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : mapIdeal κ J (mapSubalgebra κ R) = (κ : K → K') '' J R := by
  unfold mapIdeal; rw [mapSubalgebra_symm_mapSubalgebra]

theorem mapSpace_symm_mapSpace (W : Desingularization.LogRegularModels.Model k K) : mapSpace κ.symm (mapSpace κ W) = W := by
  ext R; unfold mapSpace; simp only [Set.mem_setOf_eq, AlgEquiv.symm_symm, mapSubalgebra_symm_mapSubalgebra]

theorem mapIdeal_symm_mapIdeal (J : Desingularization.LogRegularModels.IdealSheaf k K) : mapIdeal κ.symm (mapIdeal κ J) = J := by
  funext R; unfold mapIdeal; simp only [AlgEquiv.symm_symm, mapSubalgebra_symm_mapSubalgebra]; exact image_symm_image κ _

theorem mem_mapIdeal {J : Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K'} {y : K'} : y ∈ mapIdeal κ J R' ↔ κ.symm y ∈ J (mapSubalgebra κ.symm R') := by
  unfold mapIdeal; exact mem_image_iff_symm_mem κ

theorem coe_mapSubalgebra (R : Subalgebra k K) : ((mapSubalgebra κ R : Subalgebra k K') : Set K') = (κ : K → K') '' (R : Set K) := by
  unfold mapSubalgebra; rw [Subalgebra.coe_map]; rfl

theorem mapSubalgebra_mem_normalizedBlowup (hB : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ Desingularization.LogRegularModels.normalizedBlowup W J) :
    mapSubalgebra κ R' ∈ Desingularization.LogRegularModels.normalizedBlowup (mapSpace κ W) (mapIdeal κ J) := by
  obtain ⟨R, hR, j, hj, hj0, A, rfl, hsp, hdom⟩ := h
  refine ⟨mapSubalgebra κ R, (mapSubalgebra_mem_mapSpace_iff κ).2 hR, κ j, by rw [mapIdeal_mapSubalgebra]; exact ⟨j, hj, rfl⟩, by simpa using hj0, _, rfl, ?_,
    (dominates_mapSubalgebra_iff κ).2 hdom⟩
  rw [← mapSubalgebra_mem_spec_iff κ hB] at hsp
  convert hsp using 2
  rw [mapSubalgebra_normalization κ hB, mapSubalgebra_adjoin, Set.image_union, Set.image_image, ← coe_mapSubalgebra, mapIdeal_mapSubalgebra, Set.image_image]
  congr 3
  have hmap : (fun x : K => κ x / κ j) = (fun x => κ (x / j)) :=
    funext fun _ => (map_div₀ κ _ _).symm
  rw [hmap]

theorem image_spanIn (R : Subalgebra k K) (S : Set K) :
    (κ : K → K') '' Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn (mapSubalgebra κ R) ((κ : K → K') '' S) := by
  ext y; rw [mem_image_iff_symm_mem, mem_spanIn_mapSubalgebra]

theorem isCoherentIdeal_mapSpace (hB : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (h : Desingularization.LogRegularModels.IsCoherentIdeal W J) : Desingularization.LogRegularModels.IsCoherentIdeal (mapSpace κ W) (mapIdeal κ J) := by
  intro A' hA' hsub
  have hA : Desingularization.LogRegularModels.IsAffineChart (mapSubalgebra κ.symm A') := (isAffineChart_mapSubalgebra_iff κ.symm hB).2 hA'
  have hsub' : Desingularization.LogRegularModels.spec (mapSubalgebra κ.symm A') ⊆ W := by
    intro R hR
    have : mapSubalgebra κ R ∈ Desingularization.LogRegularModels.spec A' := by
      rw [← mapSubalgebra_mapSubalgebra_symm κ A']; exact (mapSubalgebra_mem_spec_iff κ hB).2 (by simpa using hR)
    have := hsub this; rwa [mapSubalgebra_mem_mapSpace_iff] at this
  obtain ⟨S, hSf, hSA, ⟨f, hfS, hf0⟩, hJS⟩ := h _ hA hsub'
  refine ⟨(κ : K → K') '' S, hSf.image _, fun y hy => ?_, ⟨κ f, ⟨f, hfS, rfl⟩, by simpa using hf0⟩, fun R' hR' => ?_⟩
  · rw [mem_image_iff_symm_mem] at hy; have := hSA hy; rw [SetLike.mem_coe, mem_mapSubalgebra] at this; simpa using this
  · have hR : mapSubalgebra κ.symm R' ∈ Desingularization.LogRegularModels.spec (mapSubalgebra κ.symm A') := (mapSubalgebra_mem_spec_iff κ.symm hB).2 hR'
    unfold mapIdeal; rw [hJS _ hR, image_spanIn, mapSubalgebra_mapSubalgebra_symm]

theorem mapIdeal_pullback (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : mapIdeal κ (Desingularization.LogRegularModels.pullback W J) = Desingularization.LogRegularModels.pullback (mapSpace κ W) (mapIdeal κ J) := by
  funext R'
  unfold Desingularization.LogRegularModels.pullback
  rw [mapIdeal, image_spanIn, mapSubalgebra_mapSubalgebra_symm]
  congr 1
  ext y
  simp only [mem_image_iff_symm_mem, Set.mem_setOf_eq]
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    refine ⟨mapSubalgebra κ R, (mapSubalgebra_mem_mapSpace_iff κ).2 hR, ?_, by rw [mapIdeal_mapSubalgebra]; exact (mem_image_iff_symm_mem κ).2 hf⟩
    rw [← mapSubalgebra_mapSubalgebra_symm κ R', dominates_mapSubalgebra_iff]; exact hd
  · rintro ⟨R₁, hR₁, hd, hf⟩
    refine ⟨mapSubalgebra κ.symm R₁, hR₁, ?_, ?_⟩
    · rw [← dominates_mapSubalgebra_iff κ, mapSubalgebra_mapSubalgebra_symm, mapSubalgebra_mapSubalgebra_symm]; exact hd
    · rw [mem_mapIdeal] at hf; exact hf

theorem isCosupportedIn_mapSpace {W : Desingularization.LogRegularModels.Model k K} {J π : Desingularization.LogRegularModels.IdealSheaf k K} (h : Desingularization.LogRegularModels.IsCosupportedIn W J π) : Desingularization.LogRegularModels.IsCosupportedIn (mapSpace κ W) (mapIdeal κ J) (mapIdeal κ π) := by
  intro R' hR' y hy
  rw [mem_mapIdeal] at hy
  have := h _ hR' hy
  rw [← mem_radical_mapSubalgebra κ, mapSubalgebra_mapSubalgebra_symm] at this
  simpa [mapIdeal] using this

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
