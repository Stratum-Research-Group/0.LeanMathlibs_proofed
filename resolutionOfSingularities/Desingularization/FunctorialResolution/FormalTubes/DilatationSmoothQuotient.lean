import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.DilatationBasics
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

def DilatationSmoothOfSmoothQuotient : Prop :=
  ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] (t : R) (W : Ideal A) (n : ℕ)
    (hW : Ideal.span {t ^ n} ≤ W.comap (algebraMap R A)),
    IsNoetherianRing R → t ∈ nonZeroDivisors R →
    Algebra.Smooth R A →
    (letI := Ideal.Quotient.algebraQuotientOfLEComap hW
     Algebra.Smooth (R ⧸ Ideal.span {t ^ n}) (A ⧸ W)) →
    Algebra.Smooth R (dilatation (algebraMap R A t) W n)

lemma smooth_dilatation_of_eq {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {a b : A} {I J : Ideal A}
    (hab : a = b) (hIJ : I = J) (n : ℕ) (h : Algebra.Smooth R (dilatation a I n)) :
    Algebra.Smooth R (dilatation b J n) := by
  subst hab
  subst hIJ
  exact h

private lemma smooth_localizationAway_of_smooth {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.Smooth R A] (g : A) : Algebra.Smooth R (Localization.Away g) := by
  haveI : Algebra.Smooth A (Localization.Away g) := Algebra.Smooth.of_isLocalization_Away g
  exact Algebra.Smooth.comp R A (Localization.Away g)

private lemma smooth_dilatation_of_isUnit {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.Smooth R A] (a : A) (ha : IsUnit a) (I : Ideal A) (n : ℕ) :
    Algebra.Smooth R (dilatation a I n) := by
  let e : A ≃ₐ[A] Localization.Away a :=
    IsLocalization.atUnits A (Submonoid.powers a) (by
      rintro _ ⟨k, rfl⟩
      exact (ha.pow k))
  have htop : dilatation a I n = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y = algebraMap A (Localization.Away a) (e.symm y) := by
      rw [← e.commutes, Algebra.algebraMap_self, RingHom.id_apply, AlgEquiv.apply_symm_apply]
    rw [hy]
    exact Subalgebra.algebraMap_mem _ _
  let f : dilatation a I n ≃ₐ[A] A :=
    (Subalgebra.equivOfEq _ _ htop).trans (Subalgebra.topEquiv.trans e.symm)
  exact Algebra.Smooth.of_equiv (f.restrictScalars R).symm

theorem smooth_dilatation_of_smooth_quotient_of_local_charts (hS3 : ExistsAdaptedCoordinatesNearPoint.{u}) (hS2 : EtaleOfDifferentialBasis.{u}) (hS4d : SmoothDilatationOfEtaleCoordinates.{u}) :
    DilatationSmoothOfSmoothQuotient.{u} := by
  intro R A _ _ _ t W n hW _ ht hA hQ
  have hloc : ∀ g : A,
      Algebra.Smooth R (dilatation (algebraMap A (Localization.Away g) (algebraMap R A t))
        (W.map (algebraMap A (Localization.Away g))) n) →
      Algebra.Smooth R (Localization.Away
        (algebraMap A (dilatation (algebraMap R A t) W n) g)) := by
    intro g hg
    obtain ⟨e⟩ := nonempty_dilatation_away_equiv R A (algebraMap R A t) W n g
    exact Algebra.Smooth.of_equiv e.symm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · 
    have hreg : IsSMulRegular A t := Module.Flat.isSMulRegular_of_nonZeroDivisors ht
    have hTA : algebraMap R A t ∈ nonZeroDivisors A := by
      rw [mem_nonZeroDivisors_iff_right]
      intro a ha
      apply hreg
      show t • a = t • (0 : A)
      rw [smul_zero, Algebra.smul_def, mul_comm]
      exact ha
    have hinj : Function.Injective (algebraMap A (Localization.Away (algebraMap R A t))) :=
      IsLocalization.injective _ (Submonoid.powers_le.mpr hTA)
    have hbot : dilatation (algebraMap R A t) W 0 = ⊥ := by
      rw [dilatation, eq_bot_iff]
      apply Algebra.adjoin_le
      rintro _ ⟨w, _, rfl⟩
      simp only [pow_zero, mul_one]
      exact Subalgebra.algebraMap_mem _ w
    let f : dilatation (algebraMap R A t) W 0 ≃ₐ[A] A :=
      (Subalgebra.equivOfEq _ _ hbot).trans (Algebra.botEquivOfInjective hinj)
    exact Algebra.Smooth.of_equiv (f.restrictScalars R).symm
  · let S : Set A := {g | Algebra.Smooth R
      (dilatation (algebraMap A (Localization.Away g) (algebraMap R A t))
        (W.map (algebraMap A (Localization.Away g))) n)}
    rw [← RingHom.smooth_algebraMap]
    refine RingHom.Smooth.ofLocalizationSpanTarget _
      (algebraMap A (dilatation (algebraMap R A t) W n) '' S) ?_ ?_
    · by_contra hne
      obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
      have hTS : algebraMap R A t ∈ S := by
        haveI : Algebra.Smooth R (Localization.Away (algebraMap R A t)) :=
          smooth_localizationAway_of_smooth _
        exact smooth_dilatation_of_isUnit _ (IsLocalization.Away.algebraMap_isUnit _) _ n
      have hTP : algebraMap A (dilatation (algebraMap R A t) W n) (algebraMap R A t) ∈ P :=
        hle (Ideal.subset_span ⟨_, hTS, rfl⟩)
      haveI : P.IsPrime := hPmax.isPrime
      have hWp : W ≤ P.comap (algebraMap A (dilatation (algebraMap R A t) W n)) := by
        intro w hw
        rw [Ideal.mem_comap]
        have hw' : algebraMap A (Localization.Away (algebraMap R A t)) w *
            IsLocalization.Away.invSelf (algebraMap R A t) ^ n ∈
              dilatation (algebraMap R A t) W n := by
          rw [dilatation]
          exact Algebra.subset_adjoin ⟨w, hw, rfl⟩
        have hsplit : algebraMap A (dilatation (algebraMap R A t) W n) w =
            ⟨_, hw'⟩ * algebraMap A (dilatation (algebraMap R A t) W n) (algebraMap R A t) ^ n := by
          apply Subtype.ext
          simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
          rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
            IsLocalization.Away.mul_invSelf, one_pow, mul_one]
        rw [hsplit]
        exact P.mul_mem_left _ (P.pow_mem_of_mem hTP n hn)
      obtain ⟨g, hgp, r, s, x, -, heq, b, hb⟩ :=
        hS3 R A t W n hW hA hQ (P.comap (algebraMap A (dilatation (algebraMap R A t) W n))) hWp
      have hgS : g ∈ S := by
        haveI : Algebra.Smooth R (Localization.Away g) := smooth_localizationAway_of_smooth g
        have het := hS2 R (Localization.Away g) r
          (fun i => algebraMap A (Localization.Away g) (x i)) inferInstance ⟨b, hb⟩
        have hd := hS4d R (Localization.Away g) t n r s
          (fun i => algebraMap A (Localization.Away g) (x i)) ht het
        refine smooth_dilatation_of_eq (IsScalarTower.algebraMap_apply R A _ t) ?_ n hd
        rw [heq, Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_image,
          Set.image_singleton, map_pow, ← IsScalarTower.algebraMap_apply]
      exact hgp (hle (Ideal.subset_span ⟨g, hgS, rfl⟩))
    · rintro ⟨_, g, hg, rfl⟩
      rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
      exact hloc g hg

theorem dilatationMap_smooth_of_local_charts (hS3 : ExistsAdaptedCoordinatesNearPoint.{u}) (hS2 : EtaleOfDifferentialBasis.{u}) (hS4d : SmoothDilatationOfEtaleCoordinates.{u}) :
    DilatationSmooth.{u} := by
  intro k A _ _ _ T
  letI : Algebra (Polynomial k) A := polynomialAlgebraOf T
  intro W n hW hA hQ
  have key := smooth_dilatation_of_smooth_quotient_of_local_charts hS3 hS2 hS4d
    (Polynomial k) A Polynomial.X W n hW inferInstance Polynomial.X_mem_nonzeroDivisors hA hQ
  have hX : algebraMap (Polynomial k) A Polynomial.X = T := by
    show (Polynomial.aeval T : Polynomial k →ₐ[k] A) Polynomial.X = T
    exact Polynomial.aeval_X T
  exact smooth_dilatation_of_eq hX rfl n key

end Desingularization.FunctorialResolution.FormalTubes
