import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.BasicOpenAffineCover
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationProjectivityConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {N d : ℕ} {g : Fin (N + 1) → A}

noncomputable def projToProjectiveSpace (hd : 1 ≤ d) (hg : ∀ i, g i ∈ 𝒜 d)
    (hsurj : ∀ n, 1 ≤ n → 𝒜 (n * d) ≤
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n).map
        (MvPolynomial.aeval g).toLinearMap) :
    Proj 𝒜 ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) :=
  (basicOpenAffineCover hd hg hsurj).openCover.glueMorphisms (fun k => chartToProjectiveSpace hg k)
    (fun k l => chartToProjectiveSpace_pullback_comm hd hg k l)

theorem awayι_comp_projToProjectiveSpace (hd : 1 ≤ d) (hg : ∀ i, g i ∈ 𝒜 d)
    (hsurj : ∀ n, 1 ≤ n → 𝒜 (n * d) ≤
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n).map
        (MvPolynomial.aeval g).toLinearMap)
    (k : Fin (N + 1)) :
    Proj.awayι 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) k)) (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one k))
      (one_mul_pos_of_one_le hd) ≫ projToProjectiveSpace hd hg hsurj = chartToProjectiveSpace hg k :=
  (basicOpenAffineCover hd hg hsurj).openCover.ι_glueMorphisms _ _ k

theorem projToProjectiveSpace_comp_toSpec (hd : 1 ≤ d) (hg : ∀ i, g i ∈ 𝒜 d)
    (hsurj : ∀ n, 1 ≤ n → 𝒜 (n * d) ≤
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n).map
        (MvPolynomial.aeval g).toLinearMap) :
    projToProjectiveSpace hd hg hsurj ≫ Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim.toSpec R N =
    Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap R (𝒜 0))) := by
  refine (basicOpenAffineCover hd hg hsurj).openCover.hom_ext _ _ fun (k : Fin (N + 1)) => ?_
  change Proj.awayι 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) k)) (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one k))
      (one_mul_pos_of_one_le hd) ≫ _ = Proj.awayι 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) k))
      (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one k)) (one_mul_pos_of_one_le hd) ≫ _
  rw [← Category.assoc, awayι_comp_projToProjectiveSpace, ← Category.assoc, Proj.awayι_toSpecZero, Desingularization.LogResolution.ExistenceOfResolution.projectiveSpaceOfDim.toSpec,
    chartToProjectiveSpace, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply,
    val_awayMapOfDegreeScaling]
  change localizationAwayMap _ _ (Localization.mk _ 1) = Localization.mk _ 1
  rw [Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
  simp only [OneMemClass.coe_one, one_mul, map_one]
  exact (MvPolynomial.aeval g).commutes r

theorem adjoin_X_eq_top : Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)
    (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)) = ⊤ := by
  rw [eq_top_iff]
  intro p _hp
  clear _hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a,
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_C _ _)⟩ :
        MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem projToProjectiveSpace_preimage_basicOpen_X (hd : 1 ≤ d) (hg : ∀ i, g i ∈ 𝒜 d)
    (hsurj : ∀ n, 1 ≤ n → 𝒜 (n * d) ≤
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n).map
        (MvPolynomial.aeval g).toLinearMap)
    (j : Fin (N + 1)) :
    projToProjectiveSpace hd hg hsurj ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X j) =
      Proj.basicOpen 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) j)) := by
  have key : ∀ k : Fin (N + 1), Proj.awayι 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) k))
      (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one k)) (one_mul_pos_of_one_le hd) ⁻¹ᵁ
        (projToProjectiveSpace hd hg hsurj ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j)) =
      Proj.awayι 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) k)) (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one k))
        (one_mul_pos_of_one_le hd) ⁻¹ᵁ Proj.basicOpen 𝒜 (aevalRingHom g (MvPolynomial.X (R := R) j)) := by
    intro k
    rw [← Scheme.Hom.comp_preimage, awayι_comp_projToProjectiveSpace, chartToProjectiveSpace, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (X_mem_homogeneousSubmodule_one k) one_pos (X_mem_homogeneousSubmodule_one j) one_pos,
      SpecMap_preimage_basicOpen,
      Proj.awayι_preimage_basicOpen 𝒜 (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one k)) (one_mul_pos_of_one_le hd)
        (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one j)) (one_mul_pos_of_one_le hd),
      ← awayMapOfDegreeScaling_isLocalizationElem_pow (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg) (X_mem_homogeneousSubmodule_one k) (X_mem_homogeneousSubmodule_one j),
      PrimeSpectrum.basicOpen_pow _ _ (by omega)]
    rfl
  ext x
  have hx := (basicOpenAffineCover hd hg hsurj).covers x
  generalize (basicOpenAffineCover hd hg hsurj).idx x = k at hx
  obtain ⟨y, rfl⟩ := hx
  exact (congrArg (y ∈ ·) (key k)).to_iff

theorem isClosedImmersion_projToProjectiveSpace (hd : 1 ≤ d) (hg : ∀ i, g i ∈ 𝒜 d)
    (hsurj : ∀ n, 1 ≤ n → 𝒜 (n * d) ≤
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n).map
        (MvPolynomial.aeval g).toLinearMap) :
    IsClosedImmersion (projToProjectiveSpace hd hg hsurj) := by
  have hsurj' : ∀ n, 1 ≤ n → ∀ a ∈ 𝒜 (n * d),
      ∃ b ∈ MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R n, aevalRingHom g b = a :=
    fun n hn a ha => by
      obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp (hsurj n hn ha)
      exact ⟨b, hb, rfl⟩
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun j : Fin (N + 1) => Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
      (MvPolynomial.X j)) ?_ fun j => ?_
  · refine Proj.iSup_basicOpen_eq_top' (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) _
      (fun j => ⟨1, X_mem_homogeneousSubmodule_one j⟩) ?_
    exact adjoin_X_eq_top
  · have hP := projToProjectiveSpace_preimage_basicOpen_X hd hg hsurj j
    have e : projToProjectiveSpace hd hg hsurj ∣_ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j) =
        (Scheme.isoOfEq _ hP).hom ≫ (Proj.basicOpenIsoSpec 𝒜 _ (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg 1 _ (X_mem_homogeneousSubmodule_one j))
          (one_mul_pos_of_one_le hd)).hom ≫
          Spec.map (CommRingCat.ofHom (awayMapOfDegreeScaling (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg) (MvPolynomial.X j))) ≫
          (Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
            (MvPolynomial.X j) (X_mem_homogeneousSubmodule_one j) one_pos).inv := by
      rw [← cancel_mono (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R)
        (MvPolynomial.X j)).ι, morphismRestrict_ι]
      simp only [Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
      rw [show Spec.map (CommRingCat.ofHom (awayMapOfDegreeScaling (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg) (MvPolynomial.X j))) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j)
            (X_mem_homogeneousSubmodule_one j) one_pos = chartToProjectiveSpace hg j from rfl,
        ← awayι_comp_projToProjectiveSpace hd hg hsurj j, ← Proj.basicOpenIsoSpec_inv_ι]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Scheme.isoOfEq_hom_ι_assoc]
    rw [e]
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
        (awayMapOfDegreeScaling (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg) (MvPolynomial.X j)))) :=
      IsClosedImmersion.spec_of_surjective _
        (awayMapOfDegreeScaling_surjective (aevalRingHom g) d (aevalRingHom_mem_of_mem_homogeneousSubmodule g hg) (X_mem_homogeneousSubmodule_one j) hsurj')
    infer_instance

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjEmbedding
