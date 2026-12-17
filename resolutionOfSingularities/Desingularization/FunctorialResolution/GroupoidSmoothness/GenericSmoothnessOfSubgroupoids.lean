import Desingularization.FunctorialResolution.GroupoidSmoothness.GenericSmoothPoints
import Desingularization.FunctorialResolution.GroupoidSmoothness.ClosureOfGroupoids
import Desingularization.FunctorialResolution.GroupoidSmoothness.GenericFreeness.GenericFreeness
import Desingularization.FunctorialResolution.GroupoidSmoothness.Translation.Translation
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

section

theorem flat_away_mul {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B) (a b : B)
    (h : ((algebraMap B (Localization.Away a)).comp φ).Flat) :
    ((algebraMap B (Localization.Away (b * a))).comp φ).Flat := by
  let T := Localization.Away (algebraMap B (Localization.Away a) b)
  let e : Localization.Away (b * a) ≃ₐ[B] T :=
    IsLocalization.algEquiv (Submonoid.powers (b * a)) (Localization.Away (b * a)) T
  have hT : ((algebraMap B T).comp φ).Flat := by
    rw [IsScalarTower.algebraMap_eq B (Localization.Away a) T, RingHom.comp_assoc]
    exact h.comp (RingHom.Flat.holdsForLocalizationAway T (algebraMap B (Localization.Away a) b))
  have he : algebraMap B (Localization.Away (b * a)) = (e.symm : T →+* Localization.Away (b * a)).comp (algebraMap B T) := by
    ext x
    simp
  rw [he, RingHom.comp_assoc]
  exact hT.comp (RingHom.Flat.of_bijective e.symm.bijective)

theorem exists_flat_away_hom {R B : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing B]
    (φ : R →+* B) (hφ : φ.FiniteType) :
    ∃ f : R, f ≠ 0 ∧ ((algebraMap B (Localization.Away (φ f))).comp φ).Flat := by
  letI := φ.toAlgebra
  haveI : Algebra.FiniteType R B := hφ
  obtain ⟨f, hf, hflat⟩ := exists_flat_away (R := R) (A := B)
  refine ⟨f, hf, ?_⟩
  rw [← RingHom.flat_algebraMap_iff,
    IsScalarTower.algebraMap_eq R B (Localization.Away (algebraMap R B f))] at hflat
  exact hflat

end

section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R] {r : ℕ}

theorem includeLeft_finiteType :
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R).FiniteType := by
  have h : (algebraMap R (R ⊗[k] R)).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  convert h using 1

theorem includeRight_finiteType :
    (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).toRingHom.FiniteType := by
  have he : (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).toRingHom =
      ((Algebra.TensorProduct.comm k R R : R ⊗[k] R ≃ₐ[k] R ⊗[k] R) : R ⊗[k] R →+* R ⊗[k] R).comp
        Algebra.TensorProduct.includeLeftRingHom := by
    ext x
    simp
  rw [he]
  exact RingHom.FiniteType.comp_surjective includeLeft_finiteType
    (Algebra.TensorProduct.comm k R R).surjective

theorem frameGroupoidRing_algebraMap_finiteType :
    ((algebraMap (MvPolynomial (Fin r × Fin r) (R ⊗[k] R)) (FrameGroupoidRing k R r)).comp
      (MvPolynomial.C : R ⊗[k] R →+* MvPolynomial (Fin r × Fin r) (R ⊗[k] R))).FiniteType := by
  refine RingHom.FiniteType.comp ?_ ?_
  · exact RingHom.finiteType_algebraMap.mpr
      (inferInstanceAs (Algebra.FiniteType _ (Localization.Away (genericMatrixPolynomial k R r).det)))
  · rw [← MvPolynomial.algebraMap_eq]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem sourceMap_finiteType : (sourceMap k R r).FiniteType := by
  unfold sourceMap
  rw [← RingHom.comp_assoc]
  exact frameGroupoidRing_algebraMap_finiteType.comp includeLeft_finiteType

theorem targetMap_finiteType : (targetMap k R r).FiniteType := by
  unfold targetMap
  rw [← RingHom.comp_assoc]
  exact frameGroupoidRing_algebraMap_finiteType.comp includeRight_finiteType

end

section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {r : ℕ}

theorem exists_flat_sourceAway_targetAway (I : Ideal (FrameGroupoidRing k R r)) :
    ∃ f : R, f ≠ 0 ∧ (sourceAway k R r I f).Flat ∧ (targetAway k R r I f).Flat := by
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  set π := Ideal.Quotient.mk (separablePart k R r I) with hπ
  have hs : (π.comp (sourceMap k R r)).FiniteType :=
    RingHom.FiniteType.comp_surjective sourceMap_finiteType Ideal.Quotient.mk_surjective
  have ht : (π.comp (targetMap k R r)).FiniteType :=
    RingHom.FiniteType.comp_surjective targetMap_finiteType Ideal.Quotient.mk_surjective
  obtain ⟨f₁, hf₁, h₁⟩ := exists_flat_away_hom _ hs
  obtain ⟨f₂, hf₂, h₂⟩ := exists_flat_away_hom _ ht
  refine ⟨f₁ * f₂, mul_ne_zero hf₁ hf₂, ?_, ?_⟩
  · show ((algebraMap _ (Localization.Away (π (sourceMap k R r (f₁ * f₂) * targetMap k R r (f₁ * f₂))))).comp
      (π.comp (sourceMap k R r))).Flat
    have hc : π (sourceMap k R r (f₁ * f₂) * targetMap k R r (f₁ * f₂)) =
        (π (sourceMap k R r f₂) * π (targetMap k R r f₁) * π (targetMap k R r f₂)) *
          (π.comp (sourceMap k R r)) f₁ := by
      simp only [map_mul, RingHom.comp_apply]
      ring
    rw [hc]
    exact flat_away_mul _ _ _ h₁
  · show ((algebraMap _ (Localization.Away (π (sourceMap k R r (f₁ * f₂) * targetMap k R r (f₁ * f₂))))).comp
      (π.comp (targetMap k R r))).Flat
    have hc : π (sourceMap k R r (f₁ * f₂) * targetMap k R r (f₁ * f₂)) =
        (π (sourceMap k R r f₁) * π (sourceMap k R r f₂) * π (targetMap k R r f₁)) *
          (π.comp (targetMap k R r)) f₂ := by
      simp only [map_mul, RingHom.comp_apply]
      ring
    rw [hc]
    exact flat_away_mul _ _ _ h₂

end

section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ}

theorem isSubgroupoidAway_mul {f : R} (g : R) {J : Ideal (FrameGroupoidRing k R r)} (h : IsSubgroupoidAway k R r f J) :
    IsSubgroupoidAway k R r (f * g) J := by
  have key : ∀ (D : Type u) [CommRing D] (σ : R →+* D), IsUnit (σ (f * g)) → IsUnit (σ f) := by
    intro D _ σ hσ
    rw [map_mul] at hσ
    exact isUnit_of_mul_isUnit_left hσ
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro D _ x hx
    exact h₁ D x (key D _ hx)
  · intro D _ x y z hx hx' hy
    exact h₂ D x y z (key D _ hx) (key D _ hx') (key D _ hy)
  · intro D _ x z hx hx'
    exact h₃ D x z (key D _ hx) (key D _ hx')

end

section

theorem generic_smoothness_of_subgroupoids_of_translation
    (htr : ∀ (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] (r : ℕ)
      (I : Ideal (FrameGroupoidRing k R r)) (f : R), f ≠ 0 → (sourceAway k R r I f).Flat → (targetAway k R r I f).Flat →
      IsSubgroupoidAway k R r f (separablePart k R r I) →
      (∃ Q : PrimeSpectrum (SeparablePartAway k R r I f),
        letI := (sourceAway k R r I f).toAlgebra; Q ∈ Algebra.smoothLocus R (SeparablePartAway k R r I f)) →
      ∃ g : R, g ≠ 0 ∧ (sourceAway k R r I (f * g)).Smooth ∧ (targetAway k R r I (f * g)).Smooth) :
    GenericSmoothnessOfSubgroupoids.{u} := by
  intro k R _ _ _ _ _ r e I hI hT
  obtain ⟨f, hf, hs, ht⟩ := exists_flat_sourceAway_targetAway (k := k) (R := R) (r := r) I
  have hgrp := isGroupoidOn_closureIdeal_of_flat I hI f hf hs ht
  obtain ⟨Q, hQ⟩ := exists_smooth_point hI f hf
  obtain ⟨g, hg, hsm, htm⟩ := htr k R r I f hf hs ht hgrp ⟨Q, hQ⟩
  exact ⟨f * g, mul_ne_zero hf hg, hsm, htm, isSubgroupoidAway_mul g hgrp,
    closureIdeal_preserves_weights e hT⟩

theorem generic_smoothness_of_subgroupoids : GenericSmoothnessOfSubgroupoids.{u} := by
  refine generic_smoothness_of_subgroupoids_of_translation ?_
  intro k R _ _ _ _ _ r I f hf hs ht hgrp hsm
  exact smooth_of_translation I f hf hs ht hgrp hsm

end

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
