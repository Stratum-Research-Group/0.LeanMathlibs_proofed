import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.Approximation.PolynomialExtension
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
namespace Approximation

open Desingularization.FunctorialResolution.FormalTubes

theorem exists_sub_mem_span_pow {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]
    {F : GenericallySmoothFamily k B} (E : EtaleCoordinateChart F A) (n : ℕ) (b : B) : ∃ a, b - E.restriction a ∈ Ideal.span {F.parameter ^ n} := by
  induction n generalizing b with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih b
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨a', ha'⟩ := E.10 c
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp ha'
    refine ⟨a + a' * E.parameter ^ n, Ideal.mem_span_singleton'.mpr ⟨d, ?_⟩⟩
    rw [map_add, map_mul, map_pow, E.restriction_parameter]
    linear_combination hc + F.parameter ^ n * hd

end Approximation

open Desingularization.FunctorialResolution.FormalTubes

private lemma algebraMap_polynomialAlgebraOf_apply {k R : Type u} [Field k] [CommRing R] [Algebra k R] (x : R) (p : k[X]) :
    @algebraMap k[X] R _ _ (polynomialAlgebraOf x) p = aeval x p := rfl

theorem second_order_vanishing_of_expansions (hΩ : DifferentialExpansionInCoordinates.{u}) (hS : FormallySmoothOverLine.{u}) (hT : KaehlerTorsionBounded.{u}) : PowMulMemSquareOfDerivatives.{u} := by
  intro k B A _ _ _ _ _ F h₃ hh₃ E
  obtain ⟨e, he⟩ := hT k B F
  refine ⟨e, fun m hm w hw hdw => ?_⟩
  letI : Algebra k[X] B := polynomialAlgebraOf F.parameter
  letI : Algebra k[X] A := polynomialAlgebraOf E.parameter
  haveI : Algebra.FormallySmooth k[X] A := hS k B A F E
  have hB : ∀ p : k[X], algebraMap k[X] B p = aeval F.parameter p :=
    algebraMap_polynomialAlgebraOf_apply F.parameter
  have hA : ∀ p : k[X], algebraMap k[X] A p = aeval E.parameter p :=
    algebraMap_polynomialAlgebraOf_apply E.parameter
  let φ : A →ₐ[k[X]] B :=
    { E.restriction.toRingHom with
      commutes' := fun p => by
        show E.restriction (algebraMap k[X] A p) = algebraMap k[X] B p
        rw [hA, hB, ← Polynomial.aeval_algHom_apply, E.restriction_parameter] }
  have hφ : ∀ a, φ a = E.restriction a := fun _ => rfl
  have hXB : algebraMap k[X] B X = F.parameter := by rw [hB, aeval_X]
  have hXA : algebraMap k[X] A X = E.parameter := by rw [hA, aeval_X]
  have hcomap : Ideal.comap φ (Ideal.span {(algebraMap k[X] B X) ^ m}) = E.vanishingIdeal m := by
    rw [hXB]
    ext x
    rfl
  have key := Approximation.pow_mul_mem_square_of_derivatives_mem φ X h₃ e E.coord (fun j a => E.derivation j a)
    (by rw [hXB]; exact hh₃) (hΩ k B A F E) (by rw [hXB]; exact he)
    (fun m b => by rw [hXB]; exact Approximation.exists_sub_mem_span_pow E m b) m hm w
    (by rw [hXB, hφ]; exact hw) (fun j => by rw [hXB, hφ]; exact hdw j)
  rw [hcomap, hXA] at key
  exact key

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
