import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.DehomogenizationAwayCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R') (N : ℕ)

noncomputable def mapGradedRingHom : totalDegreeGrading R N →+*ᵍ totalDegreeGrading R' N where
  toRingHom := MvPolynomial.map φ
  map_mem {_ _} hx := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (((MvPolynomial.mem_homogeneousSubmodule _ _).mp hx).map _)

theorem mapGradedRingHom_apply (x : MvPolynomial (Fin (N + 1)) R) : mapGradedRingHom φ N x = MvPolynomial.map φ x := rfl

variable {y : MvPolynomial (Fin (N + 1)) R} (hy : y ∈ totalDegreeGrading R N 1)

include hy in
theorem mapGradedRingHom_mem_totalDegreeGrading_one : mapGradedRingHom φ N y ∈ totalDegreeGrading R' N 1 := (mapGradedRingHom φ N).map_mem hy

noncomputable abbrev awayMapOfBaseChange : awayChartRing R N y →+* awayChartRing R' N (mapGradedRingHom φ N y) :=
  HomogeneousLocalization.Away.map (mapGradedRingHom φ N) y

theorem awayMapOfBaseChange_dehomogenize_of_mem {n : ℕ} {p : MvPolynomial (Fin (N + 1)) R} (hp : p ∈ totalDegreeGrading R N n) :
    awayMapOfBaseChange φ N (dehomogenize R N hy p) = dehomogenize R' N (mapGradedRingHom_mem_totalDegreeGrading_one φ N hy) (MvPolynomial.map φ p) := by
  rw [dehomogenize_eq_mk R N hy hp, dehomogenize_eq_mk R' N (mapGradedRingHom_mem_totalDegreeGrading_one φ N hy)
    (show MvPolynomial.map φ p ∈ totalDegreeGrading R' N n from (mapGradedRingHom φ N).map_mem hp)]
  rw [awayMapOfBaseChange, HomogeneousLocalization.Away.map_mk]
  rfl

theorem awayMapOfBaseChange_comp_dehomogenize :
    (awayMapOfBaseChange φ N).comp (dehomogenize R N hy) = (dehomogenize R' N (mapGradedRingHom_mem_totalDegreeGrading_one φ N hy)).comp (MvPolynomial.map φ) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    exact awayMapOfBaseChange_dehomogenize_of_mem φ N hy (n := 0)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ c))
  · intro j
    exact awayMapOfBaseChange_dehomogenize_of_mem φ N hy (X_mem_totalDegreeGrading_one R N j)

include hy in
theorem awayMapOfBaseChange_algebraMapAway (c : R) : awayMapOfBaseChange φ N (algebraMapAway R N y c) = algebraMapAway R' N (mapGradedRingHom φ N y) (φ c) := by
  have := congr($(awayMapOfBaseChange_comp_dehomogenize φ N hy) (MvPolynomial.C c))
  simpa [dehomogenize] using this

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R'] (N : ℕ)
  {y : MvPolynomial (Fin (N + 1)) R} (hy : y ∈ totalDegreeGrading R N 1)

@[instance_reducible]
noncomputable def algebraAwayChartRing (R : Type u) [CommRing R] (N : ℕ) (y : MvPolynomial (Fin (N + 1)) R) :
    Algebra R (awayChartRing R N y) :=
  (algebraMapAway R N y).toAlgebra

attribute [local instance] algebraAwayChartRing

open TensorProduct

noncomputable def evalToTensorAway : MvPolynomial (Fin (N + 1)) R' →+* (awayChartRing R N y ⊗[R] R') :=
  MvPolynomial.eval₂Hom Algebra.TensorProduct.includeRight.toRingHom
    (fun j => Algebra.TensorProduct.includeLeftRingHom (varDivAway R N hy j))

theorem evalToTensorAway_comp_map : (evalToTensorAway N hy).comp (MvPolynomial.map (algebraMap R R')) =
    Algebra.TensorProduct.includeLeftRingHom.comp (dehomogenize R N hy) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, MvPolynomial.map_C, evalToTensorAway, dehomogenize, MvPolynomial.eval₂Hom_C]
    exact (Algebra.TensorProduct.includeRight.commutes c).trans rfl
  · intro j
    simp [evalToTensorAway, dehomogenize]

theorem evalToTensorAway_mapGradedRingHom : evalToTensorAway N hy (mapGradedRingHom (algebraMap R R') N y) = 1 := by
  rw [mapGradedRingHom_apply, ← RingHom.comp_apply, evalToTensorAway_comp_map, RingHom.comp_apply, dehomogenize_self, map_one]

noncomputable def localizationToTensorAway : Localization (Submonoid.powers (mapGradedRingHom (algebraMap R R') N y)) →+*
    (awayChartRing R N y ⊗[R] R') :=
  IsLocalization.lift (M := Submonoid.powers (mapGradedRingHom (algebraMap R R') N y)) (g := evalToTensorAway N hy)
    (fun s => by obtain ⟨n, hn⟩ := s.2; rw [← hn, map_pow, evalToTensorAway_mapGradedRingHom]; simp)

noncomputable def awayBaseChangeToTensor : awayChartRing R' N (mapGradedRingHom (algebraMap R R') N y) →+* (awayChartRing R N y ⊗[R] R') :=
  (localizationToTensorAway N hy).comp (algebraMap _ _)

theorem awayBaseChangeToTensor_comp_dehomogenize : (awayBaseChangeToTensor N hy).comp (dehomogenize R' N (mapGradedRingHom_mem_totalDegreeGrading_one (algebraMap R R') N hy)) = evalToTensorAway N hy := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, dehomogenize, MvPolynomial.eval₂Hom_C]
    change localizationToTensorAway N hy (algebraMapAway R' N _ c).val = _
    rw [val_algebraMapAway, localizationToTensorAway, IsLocalization.lift_eq]
  · intro j
    have key : (varDivAway R' N (mapGradedRingHom_mem_totalDegreeGrading_one (algebraMap R R') N hy) j).val *
        algebraMap (MvPolynomial (Fin (N + 1)) R') (Localization (Submonoid.powers (mapGradedRingHom (algebraMap R R') N y)))
          (mapGradedRingHom (algebraMap R R') N y) = algebraMap (MvPolynomial (Fin (N + 1)) R')
            (Localization (Submonoid.powers (mapGradedRingHom (algebraMap R R') N y))) (MvPolynomial.X j) := by
      rw [varDivAway, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
      have := IsLocalization.mk'_spec (Localization (Submonoid.powers (mapGradedRingHom (algebraMap R R') N y)))
        (MvPolynomial.X j)
        (⟨mapGradedRingHom (algebraMap R R') N y ^ 1, 1, rfl⟩ : Submonoid.powers (mapGradedRingHom (algebraMap R R') N y))
      simpa using this
    have h2 := congrArg (localizationToTensorAway N hy) key
    rw [map_mul, localizationToTensorAway, IsLocalization.lift_eq, IsLocalization.lift_eq, evalToTensorAway_mapGradedRingHom, mul_one] at h2
    simp only [RingHom.comp_apply, dehomogenize, MvPolynomial.eval₂Hom_X']
    exact h2

include hy in
theorem isPushout_awayChartRing :
    IsPushout (CommRingCat.ofHom (algebraMapAway R N y)) (CommRingCat.ofHom (algebraMap R R'))
      (CommRingCat.ofHom (awayMapOfBaseChange (algebraMap R R') N))
      (CommRingCat.ofHom (algebraMapAway R' N (mapGradedRingHom (algebraMap R R') N y))) := by
  have hP := CommRingCat.isPushout_tensorProduct R (awayChartRing R N y) R'
  have w : CommRingCat.ofHom (algebraMap R (awayChartRing R N y)) ≫
      CommRingCat.ofHom (awayMapOfBaseChange (algebraMap R R') N) =
      CommRingCat.ofHom (algebraMap R R') ≫
        CommRingCat.ofHom (algebraMapAway R' N (mapGradedRingHom (algebraMap R R') N y)) := by
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    exact awayMapOfBaseChange_algebraMapAway (algebraMap R R') N hy c
  have hθl := hP.inl_desc _ _ w
  have hθr := hP.inr_desc _ _ w
  set θ := hP.desc _ _ w
  have h1 : θ.hom.comp (evalToTensorAway N hy) = dehomogenize R' N (mapGradedRingHom_mem_totalDegreeGrading_one (algebraMap R R') N hy) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have := congr($(hθr).hom c)
      simpa [evalToTensorAway, dehomogenize] using this
    · intro j
      have := congr($(hθl).hom (varDivAway R N hy j))
      have h3 := congr($(awayMapOfBaseChange_comp_dehomogenize (algebraMap R R') N hy) (MvPolynomial.X j))
      simp only [RingHom.comp_apply, dehomogenize, MvPolynomial.eval₂Hom_X', MvPolynomial.map_X] at h3
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
      simp only [RingHom.comp_apply, evalToTensorAway, dehomogenize, MvPolynomial.eval₂Hom_X']
      rw [this, h3]
  let e : CommRingCat.of (awayChartRing R N y ⊗[R] R') ≅ CommRingCat.of (awayChartRing R' N (mapGradedRingHom (algebraMap R R') N y)) :=
    { hom := θ
      inv := CommRingCat.ofHom (awayBaseChangeToTensor (R' := R') N hy)
      hom_inv_id := by
        apply hP.hom_ext
        · rw [reassoc_of% hθl, Category.comp_id]
          refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
          obtain ⟨p, rfl⟩ := dehomogenize_surjective R N hy a
          have h4 := congr($(awayMapOfBaseChange_comp_dehomogenize (algebraMap R R') N hy) p)
          have h5 := congr($(awayBaseChangeToTensor_comp_dehomogenize (R' := R') N hy) (MvPolynomial.map (algebraMap R R') p))
          have h6 := congr($(evalToTensorAway_comp_map (R' := R') N hy) p)
          simp only [RingHom.comp_apply] at h4 h5 h6
          simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
          rw [h4, h5, h6]
        · rw [reassoc_of% hθr, Category.comp_id]
          refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
          have h5 := congr($(awayBaseChangeToTensor_comp_dehomogenize (R' := R') N hy) (MvPolynomial.C c))
          simp only [RingHom.comp_apply, dehomogenize, MvPolynomial.eval₂Hom_C] at h5
          simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
          rw [h5]
          simp [evalToTensorAway]
      inv_hom_id := by
        refine CommRingCat.hom_ext (RingHom.ext fun b => ?_)
        obtain ⟨q, rfl⟩ := dehomogenize_surjective R' N (mapGradedRingHom_mem_totalDegreeGrading_one (algebraMap R R') N hy) b
        have h5 := congr($(awayBaseChangeToTensor_comp_dehomogenize (R' := R') N hy) q)
        have h7 := congr($(h1) q)
        simp only [RingHom.comp_apply] at h5 h7
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
          CommRingCat.hom_id, RingHom.id_apply]
        rw [h5, h7] }
  exact hP.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e (by simp) (by simp)
    (by simpa [e] using hθl) (by simpa [e] using hθr)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange
