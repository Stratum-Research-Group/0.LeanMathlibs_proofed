import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev totalDegreeGrading (S : Type u) [CommRing S] (N : ℕ) :
    ℕ → Submodule S (MvPolynomial (Fin (N + 1)) S) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) S

theorem X_mem_totalDegreeGrading_one (S : Type u) [CommRing S] (N : ℕ) (j : Fin (N + 1)) :
    (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) S) ∈ totalDegreeGrading S N 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X S j)

theorem eval₂_mul_of_isHomogeneous {S C σ : Type*} [CommRing S] [CommRing C] (f : S →+* C)
    (g : σ → C) (u : C) {p : MvPolynomial σ S} {n : ℕ} (hp : p.IsHomogeneous n) :
    MvPolynomial.eval₂ f (fun j => u * g j) p = u ^ n * MvPolynomial.eval₂ f g p := by
  classical
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

section

variable (S : Type u) [CommRing S] (N : ℕ) {y : MvPolynomial (Fin (N + 1)) S} (hy : y ∈ totalDegreeGrading S N 1)

noncomputable abbrev awayChartRing (y : MvPolynomial (Fin (N + 1)) S) :=
  HomogeneousLocalization.Away (totalDegreeGrading S N) y

noncomputable def varDivAway (j : Fin (N + 1)) : awayChartRing S N y :=
  HomogeneousLocalization.Away.mk (totalDegreeGrading S N) hy 1 (MvPolynomial.X j) (by simpa using X_mem_totalDegreeGrading_one S N j)

noncomputable def algebraMapAway (y : MvPolynomial (Fin (N + 1)) S) : S →+* awayChartRing S N y :=
  (algebraMap (totalDegreeGrading S N 0) (awayChartRing S N y)).comp (algebraMap S (totalDegreeGrading S N 0))

noncomputable def dehomogenize : MvPolynomial (Fin (N + 1)) S →+* awayChartRing S N y :=
  MvPolynomial.eval₂Hom (algebraMapAway S N y) (varDivAway S N hy)

theorem val_algebraMapAway (c : S) :
    (algebraMapAway S N y c).val = algebraMap (MvPolynomial (Fin (N + 1)) S) _ (MvPolynomial.C c) := by
  simp [algebraMapAway, HomogeneousLocalization.algebraMap_eq, HomogeneousLocalization.fromZeroRingHom]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (S : Type u) [CommRing S] (N : ℕ) {y : MvPolynomial (Fin (N + 1)) S} (hy : y ∈ totalDegreeGrading S N 1)

theorem dehomogenize_eq_mk {n : ℕ} {p : MvPolynomial (Fin (N + 1)) S} (hp : p ∈ totalDegreeGrading S N n) :
    dehomogenize S N hy p = HomogeneousLocalization.Away.mk (totalDegreeGrading S N) hy n p (by simpa using hp) := by
  apply HomogeneousLocalization.val_injective
  set u : Localization (Submonoid.powers y) := Localization.mk 1 ⟨y, 1, pow_one y⟩ with hu
  have h1 : (dehomogenize S N hy p).val = MvPolynomial.eval₂
      ((algebraMap (MvPolynomial (Fin (N + 1)) S) (Localization (Submonoid.powers y))).comp
        MvPolynomial.C) (fun j => u * algebraMap (MvPolynomial (Fin (N + 1)) S) (Localization (Submonoid.powers y))
          (MvPolynomial.X j)) p := by
    change algebraMap (awayChartRing S N y) (Localization (Submonoid.powers y))
      (MvPolynomial.eval₂Hom _ _ p) = _
    rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, MvPolynomial.coe_eval₂Hom]
    congr 1
    funext j
    change (varDivAway S N hy j).val = _
    rw [varDivAway, HomogeneousLocalization.Away.val_mk, hu, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  rw [h1, eval₂_mul_of_isHomogeneous _ _ _ ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hp)]
  have h2 : MvPolynomial.eval₂
      ((algebraMap (MvPolynomial (Fin (N + 1)) S) (Localization (Submonoid.powers y))).comp
        MvPolynomial.C) (fun j => algebraMap (MvPolynomial (Fin (N + 1)) S) (Localization (Submonoid.powers y))
          (MvPolynomial.X j)) p = algebraMap _ _ p := by
    have := MvPolynomial.eval₂_comp_left
      (algebraMap (MvPolynomial (Fin (N + 1)) S) (Localization (Submonoid.powers y)))
      MvPolynomial.C MvPolynomial.X p
    rw [MvPolynomial.eval₂_eta] at this
    exact this.symm
  rw [h2, HomogeneousLocalization.Away.val_mk, hu, Localization.mk_pow,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

theorem dehomogenize_surjective : Function.Surjective (dehomogenize S N hy) := by
  intro a
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (totalDegreeGrading S N) hy a
  exact ⟨p, dehomogenize_eq_mk S N hy (by simpa using hp)⟩

theorem dehomogenize_self : dehomogenize S N hy y = 1 := by
  rw [dehomogenize_eq_mk S N hy (n := 1) hy]
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  convert Localization.mk_self (⟨y ^ 1, 1, rfl⟩ : Submonoid.powers y) using 2
  simp

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveSpaceBaseChange
