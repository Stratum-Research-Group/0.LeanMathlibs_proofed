import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFinitenessComparison.QuasiExcellentStrictResolution
open AlgebraicGeometry CategoryTheory TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution.QuasiExcellentComparison

theorem nonRegularLocus_eq_nonRegularLocus (X : Scheme.{u}) : CohenStructureAndGRings.nonRegularLocus X = QuasiExcellentResolution.nonRegularLocus X := rfl

theorem isRegularLocalRing_localization_of_ringEquiv {S T : Type u} [CommRing S] [CommRing T] (e : S ≃+* T)
    (h : ∀ (P : Ideal S) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P))
    (Q : Ideal T) [Q.IsPrime] : IsRegularLocalRing (Localization.AtPrime Q) := by
  have hQ : (Q.comap e).IsPrime := Ideal.comap_isPrime _ _
  have := h (Q.comap e)
  refine IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime (Q.comap e))
    (IsLocalization.ringEquivOfRingEquiv (M := (Q.comap e).primeCompl) (T := Q.primeCompl)
      (Localization.AtPrime (Q.comap e)) (Localization.AtPrime Q) e ?_)
  ext y
  simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk,
    Set.mem_compl_iff, SetLike.mem_coe, Ideal.mem_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨e.symm y, by simpa using hy, by simp⟩

def IsGeometricallyRegularImpliesFinitelyGenerated : Prop :=
  ∀ (k R : Type u) [Field k] [CommRing R] [Algebra k R], QuasiExcellentResolution.IsGeometricallyRegular k R → CohenStructureAndGRings.IsGeometricallyRegular k R

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution.QuasiExcellentComparison
