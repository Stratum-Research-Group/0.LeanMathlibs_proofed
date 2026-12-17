import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothIsRegular
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpennessOfRegularLocus

universe u v

theorem isOpen_regularLocus_of_ringEquiv {A : Type u} {B : Type v} [CommRing A] [CommRing B] (e : A ≃+* B)
    (hA : IsOpen {P : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime P.asIdeal)}) :
    IsOpen {P : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} := by
  have hset : {P : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} =
      (PrimeSpectrum.comap (e : A →+* B)) ⁻¹'
        {P : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    have hM : Submonoid.map (e : A →+* B).toMonoidHom (P.asIdeal.comap (e : A →+* B)).primeCompl =
        P.asIdeal.primeCompl :=
      Submonoid.map_comap_eq_of_surjective (f := (e : A →+* B)) e.surjective P.asIdeal.primeCompl
    let φ : Localization.AtPrime (P.asIdeal.comap (e : A →+* B)) ≃+* Localization.AtPrime P.asIdeal :=
      IsLocalization.ringEquivOfRingEquiv (M := (P.asIdeal.comap (e : A →+* B)).primeCompl)
        (T := P.asIdeal.primeCompl) _ _ e hM
    constructor
    · intro hP
      have := hP
      exact IsRegularLocalRing.of_ringEquiv φ.symm
    · intro hP
      have : IsRegularLocalRing (Localization.AtPrime (P.asIdeal.comap (e : A →+* B))) := hP
      exact IsRegularLocalRing.of_ringEquiv φ
  rw [hset]
  exact (PrimeSpectrum.continuous_comap _).isOpen_preimage _ hA

theorem isOpen_regularLocus_of_finiteType (h : RegularLocusOpenOfFiniteTypeInt) (B : Type u) [CommRing B] [Algebra.FiniteType ℤ B] :
    IsOpen {P : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType ℤ B›
  have : Algebra.FiniteType ℤ (MvPolynomial (Fin n) ℤ ⧸ RingHom.ker f) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ (RingHom.ker f))
      (Ideal.Quotient.mkₐ_surjective ℤ _)
  exact isOpen_regularLocus_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)
    (@h (MvPolynomial (Fin n) ℤ ⧸ RingHom.ker f) _ (by convert this <;> rfl))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpennessOfRegularLocus
