import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.DilatationUniversality
universe u

namespace Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness

open Desingularization.FunctorialResolution.FormalTubes MvPolynomial
open scoped TensorProduct

noncomputable section

lemma algebraMap_mem_nonZeroDivisors_of_isLocalization {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (M : Submonoid R)
    [IsLocalization M S] {x : R} (hx : x ∈ nonZeroDivisors R) :
    algebraMap R S x ∈ nonZeroDivisors S := by
  rw [mem_nonZeroDivisors_iff_right] at hx ⊢
  intro y hy
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M y
  dsimp only at hy ⊢
  rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hy
  obtain ⟨c, hc⟩ := hy
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨c, hx _ (by rw [← hc]; ring)⟩

lemma generator_mem_dilatation {A : Type*} [CommRing A] (T : A) (n : ℕ) (I : Ideal A) {w : A} (hw : w ∈ I) :
    algebraMap A (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n ∈ dilatation T I n := by
  unfold dilatation
  exact Algebra.subset_adjoin ⟨w, hw, rfl⟩

lemma dilatation_le_of_generators {A : Type*} [CommRing A] (T : A) (n : ℕ) (I : Ideal A) (S : Subring (Localization.Away T))
    (hS : ∀ a : A, algebraMap A _ a ∈ S)
    (hI : ∀ w ∈ I, algebraMap A (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n ∈ S)
    {x : Localization.Away T} (hx : x ∈ dilatation T I n) : x ∈ S := by
  let S' : Subalgebra A (Localization.Away T) :=
    { S with algebraMap_mem' := hS }
  have hle : dilatation T I n ≤ S' := by
    unfold dilatation
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨w, hw, rfl⟩
    exact hI w hw
  exact hle hx

lemma parameter_mem_nonZeroDivisors_dilatation {A : Type*} [CommRing A] (T : A) (n : ℕ) (I : Ideal A) :
    algebraMap A (dilatation T I n) T ∈ nonZeroDivisors (dilatation T I n) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  have hu : IsUnit (algebraMap A (Localization.Away T) T) := IsLocalization.Away.algebraMap_isUnit T
  apply Subtype.ext
  have h := congrArg Subtype.val hy
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Subalgebra.coe_zero] at h
  simpa using (hu.mul_left_eq_zero).mp h

lemma dilatation_ringHom_ext {A Q : Type*} [CommRing A] [CommRing Q] (T : A) (n : ℕ) (I : Ideal A) (G : Set A)
    (hGI : Ideal.span G = I) (f g : dilatation T I n →+* Q)
    (hA : ∀ a, f (algebraMap A _ a) = g (algebraMap A _ a))
    (hgen : ∀ w (hw : w ∈ G), f ⟨_, generator_mem_dilatation T n I (hGI ▸ Ideal.subset_span hw)⟩ =
      g ⟨_, generator_mem_dilatation T n I (hGI ▸ Ideal.subset_span hw)⟩) : f = g := by
  have key : ∀ w ∈ Ideal.span G, ∀ h : w ∈ I,
      f ⟨_, generator_mem_dilatation T n I h⟩ = g ⟨_, generator_mem_dilatation T n I h⟩ := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => intro h; exact hgen x hx
    | zero =>
      intro h
      have e : (⟨_, generator_mem_dilatation T n I h⟩ : dilatation T I n) = 0 := Subtype.ext (by simp)
      rw [e, map_zero, map_zero]
    | add x y hx hy ihx ihy =>
      intro h
      have hx' : x ∈ I := hGI ▸ hx
      have hy' : y ∈ I := hGI ▸ hy
      have e : (⟨_, generator_mem_dilatation T n I h⟩ : dilatation T I n) =
          ⟨_, generator_mem_dilatation T n I hx'⟩ + ⟨_, generator_mem_dilatation T n I hy'⟩ :=
        Subtype.ext (by simp [add_mul])
      rw [e, RingHom.map_add, RingHom.map_add, ihx hx', ihy hy']
    | smul a x hx ih =>
      intro h
      have hx' : x ∈ I := hGI ▸ hx
      have e : (⟨_, generator_mem_dilatation T n I h⟩ : dilatation T I n) =
          algebraMap A _ a * ⟨_, generator_mem_dilatation T n I hx'⟩ :=
        Subtype.ext (by simp [mul_assoc])
      rw [e, map_mul, map_mul, hA, ih hx']
  have main : ∀ (x : Localization.Away T)
      (hx : x ∈ Algebra.adjoin A {x | ∃ w ∈ I, x = algebraMap A (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n}),
      f ⟨x, hx⟩ = g ⟨x, hx⟩ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      exact key w (hGI ▸ hw) hw
    | algebraMap r => exact hA r
    | add x y hx hy ihx ihy =>
      change f (⟨x, hx⟩ + ⟨y, hy⟩) = g (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [RingHom.map_add, RingHom.map_add, ihx, ihy]
    | mul x y hx hy ihx ihy =>
      change f (⟨x, hx⟩ * ⟨y, hy⟩) = g (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, map_mul, ihx, ihy]
  ext ⟨x, hx⟩
  exact main x hx

lemma exists_first_order_taylor {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι k) (u v : ι → B) (t : B) :
    ∃ r : B, aeval (fun l => u l + t * v l) p =
      aeval u p + t * ∑ l, aeval u (pderiv l p) * v l + t ^ 2 * r := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    exact ⟨r + s, by simp only [map_add, hr, hs, add_mul, Finset.sum_add_distrib]; ring⟩
  | mul_X p i hp =>
    obtain ⟨r, hr⟩ := hp
    refine ⟨r * u i + (∑ l, aeval u (pderiv l p) * v l) * v i + t * r * v i, ?_⟩
    have hsum : ∑ l, aeval u (pderiv l (p * X i)) * v l =
        (∑ l, aeval u (pderiv l p) * v l) * u i + aeval u p * v i := by
      simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, smul_eq_mul, map_add, map_mul, aeval_X,
        add_mul, Finset.sum_add_distrib, Finset.sum_mul, apply_ite (aeval u), map_zero,
        mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hsum]
    simp only [map_mul, aeval_X, hr]
    ring

private lemma nontrivial_tensorProduct_of_fields (F K L : Type u) [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] : Nontrivial (K ⊗[F] L) :=
  inferInstance

lemma exists_field_lift_of_comap_eq_ker {R S K : Type u} [CommRing R] [CommRing S] [Field K] (f : R →+* S) (ψ : R →+* K)
    (Q : Ideal S) [Q.IsPrime] (hQ : Q.comap f = RingHom.ker ψ) :
    ∃ (K' : Type u) (_ : Field K') (ι : K →+* K') (θ : S →+* K'), θ.comp f = ι.comp ψ := by
  classical
  have : (Q.comap f).IsPrime := Ideal.comap_isPrime f Q
  let i1 : R ⧸ Q.comap f →+* K := ψ.kerLift.comp (Ideal.quotEquivOfEq hQ).toRingHom
  have hi1 : Function.Injective i1 := ψ.kerLift_injective.comp (Ideal.quotEquivOfEq hQ).injective
  let j : S →+* FractionRing (S ⧸ Q) := (algebraMap (S ⧸ Q) (FractionRing (S ⧸ Q))).comp (Ideal.Quotient.mk Q)
  let i2 : R ⧸ Q.comap f →+* FractionRing (S ⧸ Q) :=
    (algebraMap (S ⧸ Q) (FractionRing (S ⧸ Q))).comp (Ideal.quotientMap Q f le_rfl)
  have hi2 : Function.Injective i2 :=
    (IsFractionRing.injective (S ⧸ Q) (FractionRing (S ⧸ Q))).comp Ideal.quotientMap_injective
  letI : Algebra (FractionRing (R ⧸ Q.comap f)) K := (IsFractionRing.lift hi1).toAlgebra
  letI : Algebra (FractionRing (R ⧸ Q.comap f)) (FractionRing (S ⧸ Q)) := (IsFractionRing.lift hi2).toAlgebra
  haveI := nontrivial_tensorProduct_of_fields (FractionRing (R ⧸ Q.comap f)) K (FractionRing (S ⧸ Q))
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[FractionRing (R ⧸ Q.comap f)] FractionRing (S ⧸ Q))
  letI := Ideal.Quotient.field m
  refine ⟨_ ⧸ m, inferInstance, (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk m).comp ((Algebra.TensorProduct.includeRight (R := FractionRing (R ⧸ Q.comap f))
      (A := K)).toRingHom.comp j), ?_⟩
  ext r
  have h1 : ψ r = algebraMap (FractionRing (R ⧸ Q.comap f)) K
      (algebraMap (R ⧸ Q.comap f) _ (Ideal.Quotient.mk _ r)) := by
    change ψ r = IsFractionRing.lift hi1 _
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have h2 : j (f r) = algebraMap (FractionRing (R ⧸ Q.comap f)) (FractionRing (S ⧸ Q))
      (algebraMap (R ⧸ Q.comap f) _ (Ideal.Quotient.mk _ r)) := by
    change j (f r) = IsFractionRing.lift hi2 _
    rw [IsFractionRing.lift_algebraMap]
    rfl
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply]
  rw [h1, h2, Algebra.TensorProduct.tmul_one_eq_one_tmul]

lemma smooth_mvPolynomial_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.Smooth) (σ : Type) :
    (MvPolynomial.map f : MvPolynomial σ R →+* MvPolynomial σ S).Smooth := by
  letI := f.toAlgebra
  letI : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := (MvPolynomial.map (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R (MvPolynomial σ R) (MvPolynomial σ S) :=
    IsScalarTower.of_algebraMap_eq (fun r => by simp [RingHom.algebraMap_toAlgebra, MvPolynomial.algebraMap_eq])
  haveI : Algebra.IsPushout R S (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.instIsPushout
  exact RingHom.Smooth.isStableUnderBaseChange R S (MvPolynomial σ R) (MvPolynomial σ S) hf

lemma smooth_algebraMap_mvPolynomial {R : Type u} [CommRing R] (σ : Type) [Finite σ] :
    (algebraMap R (MvPolynomial σ R)).Smooth := by
  rw [RingHom.smooth_algebraMap]
  exact Algebra.Smooth.mk

end

end Desingularization.FunctorialResolution.JetTubes.DilatationSmoothness
