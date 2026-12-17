import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjMapToProjectiveSpace
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationProjectivityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum HomogeneousLocalization Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness

attribute [local instance] MvPolynomial.gradedAlgebra

section
variable {R : Type u} [CommRing R] {N : ℕ} {i : Fin (N + 1)} {K : Type u} [Field K] [Algebra R K]
  {ρ : Away (totalDegreeGrading R N) (MvPolynomial.X i) →+* K}

theorem isIso_chart_of_functionField_generated (hK : ∀ r : R, algebraMap R K r = dehomogenizeComp i ρ (MvPolynomial.C r))
    (hGen : ∀ β : K, ∃ a b, ρ b ≠ 0 ∧ β * ρ b = ρ a) :
    haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
    ∃ σ : (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)).functionField ≃+* K,
      ∀ a, σ (chartToFunctionField (Away.map (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)) (MvPolynomial.X i) a)) = ρ a := by
  haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
  haveI : Nonempty (Proj.basicOpen (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range) (imageOfChartVariable (i := i) (ρ := ρ))) :=
    ⟨⟨_, mem_basicOpen_imageOfChartVariable⟩⟩
  have hD := Proj.isAffineOpen_basicOpen (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range) _
    (imageOfChartVariable_mem (i := i) (ρ := ρ)) one_pos
  haveI hfr := functionField_isFractionRing_of_isAffineOpen _ _ hD
  let e := Proj.basicOpenIsoAway (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range) _ (imageOfChartVariable_mem (i := i) (ρ := ρ)) one_pos
  let g := (awayHomogeneousIntegralClosureToField (evalOne_imageOfChartVariable_ne_zero (i := i) (ρ := ρ))).comp e.inv.hom
  have hg : Function.Injective g :=
    (awayHomogeneousIntegralClosureToField_injective imageOfChartVariable_mem evalOne_imageOfChartVariable_ne_zero).comp (ConcreteCategory.bijective_of_isIso e.inv).1
  let σ' := IsFractionRing.lift (K := (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)).functionField) hg
  have hσκ : ∀ a, σ' (chartToFunctionField a) = awayHomogeneousIntegralClosureToField evalOne_imageOfChartVariable_ne_zero a := by
    intro a
    have h1 : chartToFunctionField a = algebraMap _ (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)).functionField (e.hom a) := rfl
    rw [h1, IsFractionRing.lift_algebraMap]
    show awayHomogeneousIntegralClosureToField evalOne_imageOfChartVariable_ne_zero (e.inv.hom (e.hom.hom a)) = _
    rw [← CommRingCat.comp_apply, e.hom_inv_id, CommRingCat.id_apply]
  have hσρ : ∀ a, σ' (chartToFunctionField (Away.map (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)) (MvPolynomial.X i) a)) = ρ a :=
    fun a => (hσκ _).trans (awayHomogeneousIntegralClosureToField_awayMap hK a)
  have hsurj : Function.Surjective σ' := by
    intro β
    obtain ⟨a, b, hb, hab⟩ := hGen β
    refine ⟨chartToFunctionField (Away.map (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)) (MvPolynomial.X i) a) /
      chartToFunctionField (Away.map (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)) (MvPolynomial.X i) b), ?_⟩
    rw [map_div₀, hσρ, hσρ, ← hab, mul_div_cancel_right₀ _ hb]
  exact ⟨RingEquiv.ofBijective σ' ⟨σ'.injective, hsurj⟩, hσρ⟩

theorem genericPoint_comp_projMapToProjectiveSpace_eq (hK : ∀ r : R, algebraMap R K r = dehomogenizeComp i ρ (MvPolynomial.C r))
    (hGen : ∀ β : K, ∃ a b, ρ b ≠ 0 ∧ β * ρ b = ρ a) :
    haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
    ∃ E : Spec (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)).functionField ≅ Spec (CommRingCat.of K),
      E.hom ≫ Spec.map (CommRingCat.ofHom ρ) ≫
          Proj.awayι (totalDegreeGrading R N) (MvPolynomial.X i) (X_mem_totalDegreeGrading_one R N i) one_pos =
        (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)).fromSpecStalk (genericPoint _) ≫ projMapToProjectiveSpace (i := i) (ρ := ρ) := by
  haveI := isIntegral_proj_range_toUnivariatePolynomial (i := i) (ρ := ρ)
  obtain ⟨σ, hσ⟩ := isIso_chart_of_functionField_generated hK hGen
  let f : CommRingCat.of K ⟶ (Proj (homogeneousIntegralClosureGrading (univariateGrading R K) (toUnivariatePolynomial i ρ).range)).functionField :=
    CommRingCat.ofHom σ.symm.toRingHom
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).2 σ.symm.bijective
  refine ⟨asIso (Spec.map f), ?_⟩
  rw [fromSpecStalk_genericPoint_proj_comp_eq, asIso_hom, ← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  change σ.symm (ρ a) = chartToFunctionField (Away.map (toHomogeneousIntegralClosure (toUnivariatePolynomial i ρ) (toUnivariatePolynomial_mem i ρ)) (MvPolynomial.X i) a)
  rw [← hσ a]
  exact σ.symm_apply_apply _
end

theorem exists_mem_basicOpen_X {R : Type u} [CommRing R] {N : ℕ} (x : projectiveSpaceOfDim R N) :
    ∃ i : Fin (N + 1), x ∈ Proj.basicOpen (totalDegreeGrading R N) (MvPolynomial.X i) := by
  by_contra h
  push Not at h
  have hsub : (HomogeneousIdeal.irrelevant (totalDegreeGrading R N)).toIdeal ≤ x.asHomogeneousIdeal.toIdeal := by
    refine (irrelevant_le_span_X R N).trans (Ideal.span_le.2 ?_)
    rintro _ ⟨m, rfl⟩
    have hm := h m
    rwa [Proj.mem_basicOpen, not_not] at hm
  exact x.not_irrelevant_le hsub

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure
