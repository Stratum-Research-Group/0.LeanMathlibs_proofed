import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ReesAlgebraGradedHom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ReesAlgebraCharts

section

theorem eval₂_mem_of_isHomogeneous {R B ι τ : Type*} [CommRing R] [CommRing B] [SetLike τ B]
    [AddSubmonoidClass τ B] {ℬ : ℕ → τ} [SetLike.GradedMonoid ℬ] (f : R →+* B)
    (hf : ∀ r, f r ∈ ℬ 0) (g : ι → B) (hg : ∀ c, g c ∈ ℬ 1) {p : MvPolynomial ι R} {n : ℕ}
    (hp : p.IsHomogeneous n) : MvPolynomial.eval₂ f g p ∈ ℬ n := by
  classical
  rw [MvPolynomial.eval₂_eq]
  refine sum_mem fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  have h1 : ∏ i ∈ d.support, g i ^ d i ∈ ℬ (∑ i ∈ d.support, d i • 1) :=
    SetLike.prod_pow_mem_graded _ _ _ _ fun i _ => hg i
  simp only [smul_eq_mul, mul_one, hdeg] at h1
  have := SetLike.mul_mem_graded (hf (p.coeff d)) h1
  rwa [zero_add] at this

end

section

open Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup Polynomial

variable {R S : Type u} [CommRing R] [CommRing S]

theorem map_mem_reesAlgebra_of_map_le (φ : R →+* S) (I : Ideal R) (L : Ideal S) (hL : I.map φ ≤ L)
    (p : reesAlgebra I) : Polynomial.map φ (p : R[X]) ∈ reesAlgebra L := by
  intro i
  rw [Polynomial.coeff_map]
  refine Ideal.pow_right_mono hL i ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (p.2 i)

noncomputable def reesRingHomOfMapLe (φ : R →+* S) (I : Ideal R) (L : Ideal S) (hL : I.map φ ≤ L) :
    reesAlgebra I →+* reesAlgebra L :=
  RingHom.codRestrict ((Polynomial.mapRingHom φ).comp (reesAlgebra I).val.toRingHom)
    (reesAlgebra L) (map_mem_reesAlgebra_of_map_le φ I L hL)

@[simp] theorem reesRingHomOfMapLe_coe (φ : R →+* S) (I : Ideal R) (L : Ideal S) (hL : I.map φ ≤ L)
    (p : reesAlgebra I) :
    ((reesRingHomOfMapLe φ I L hL p : reesAlgebra L) : S[X]) = Polynomial.map φ (p : R[X]) := rfl

noncomputable def reesGradedHomOfMapLe (φ : R →+* S) (I : Ideal R) (L : Ideal S) (hL : I.map φ ≤ L) :
    Desingularization.Blowup.reesGrading I →+*ᵍ Desingularization.Blowup.reesGrading L where
  __ := reesRingHomOfMapLe φ I L hL
  map_mem {n p} hp := by
    rw [Desingularization.Blowup.mem_reesGrading_iff_coeff] at hp ⊢
    intro i hi
    simp [hp i hi]

theorem reesGradedHomOfMapLe_apply (φ : R →+* S) (I : Ideal R) (L : Ideal S) (hL : I.map φ ≤ L)
    (p : reesAlgebra I) : reesGradedHomOfMapLe φ I L hL p = reesRingHomOfMapLe φ I L hL p := rfl

set_option backward.isDefEq.respectTransparency false in
theorem projMap_reesGradedHomOfMapLe_comp_toSpec (φ : R →+* S) (I : Ideal R) (L : Ideal S) (hL : I.map φ ≤ L)
    (hρ : HomogeneousIdeal.irrelevant (Desingularization.Blowup.reesGrading L) ≤
      (HomogeneousIdeal.irrelevant (Desingularization.Blowup.reesGrading I)).map (reesGradedHomOfMapLe φ I L hL)) :
    Proj.map (reesGradedHomOfMapLe φ I L hL) hρ ≫ Desingularization.Blowup.AffineBlowup.toSpec I =
      Desingularization.Blowup.AffineBlowup.toSpec L ≫ Spec.map (CommRingCat.ofHom φ) := by
  refine (Proj.mapAffineOpenCover _ hρ).openCover.hom_ext _ _ fun s => ?_
  obtain ⟨i, a, ha⟩ := s
  change Proj.awayι _ (reesGradedHomOfMapLe φ I L hL a) (GradedRingHom.map_mem _ ha) i.2 ≫ _ =
    Proj.awayι _ (reesGradedHomOfMapLe φ I L hL a) (GradedRingHom.map_mem _ ha) i.2 ≫ _
  rw [Proj.awayι_comp_map_assoc (reesGradedHomOfMapLe φ I L hL) hρ i.2 a ha]
  simp only [Desingularization.Blowup.AffineBlowup.toSpec]
  rw [Proj.awayι_toSpecZero_assoc, Category.assoc, Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  simp only [RingHom.comp_apply, fromZeroRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk, val_mk]
  have : reesGradedHomOfMapLe φ I L hL (Desingularization.Blowup.reesDegreeZeroEquiv I r : reesAlgebra I) =
      (Desingularization.Blowup.reesDegreeZeroEquiv L (φ r) : reesAlgebra L) := by
    apply Subtype.ext
    rw [reesGradedHomOfMapLe_apply, reesRingHomOfMapLe_coe, Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe, Desingularization.Blowup.reesDegreeZeroEquiv_coe_coe,
      Polynomial.map_C]
  congr 1
  apply Subtype.ext
  simp

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ReesAlgebraCharts
