import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.UniversalQuotientIso
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.PBasisCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

namespace UniversalQuotientRing
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UniversalReductionRing (universalRing modP PolyVars modPPolyRing)

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe w

variable {p : ℕ} [Fact p.Prime] {n nB r' : ℕ} {S : Type w} [CommRing S]
variable (Ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τL : LocalTranslation p Ch r' nB)

theorem unitPreimageSubmonoid_le_nonZeroDivisors [Nontrivial (universalRing τL.h τL.tau)] [IsDomain (modP p S)] : unitPreimageSubmonoid Ch τL ≤ nonZeroDivisors (modPPolyRing p n r' nB S) := by
  intro m hm
  have hu : IsUnit (polyToUniversal Ch τL m) := (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 hm)
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rintro rfl
  rw [map_zero] at hu
  exact not_isUnit_zero hu

theorem isDomain_localizedRing [Nontrivial (universalRing τL.h τL.tau)] [IsDomain (modP p S)] : IsDomain (localizedRing Ch τL) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (localizedRing Ch τL) (unitPreimageSubmonoid_le_nonZeroDivisors Ch τL)

theorem coordinate_ne_zero [Nontrivial (universalRing τL.h τL.tau)] [IsDomain (modP p S)] (i : Fin n) : coordinate Ch τL i ≠ 0 := by
  intro h
  have hinj := IsLocalization.injective (localizedRing Ch τL) (unitPreimageSubmonoid_le_nonZeroDivisors Ch τL)
  have h1 : (MvPolynomial.C (Ideal.Quotient.mk _ (Ch.coord i)) : modPPolyRing p n r' nB S) = 0 :=
    hinj (by rw [map_zero]; exact h)
  rw [MvPolynomial.C_eq_zero] at h1
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.UniversalQuotientRing.mk_coord_ne_zero Ch i h1

theorem boundaryMonomial_ne_zero [Nontrivial (universalRing τL.h τL.tau)] [IsDomain (modP p S)] : boundaryMonomial Ch τL ≠ 0 := by
  haveI := isDomain_localizedRing Ch τL
  rw [boundaryMonomial, Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (coordinate_ne_zero Ch τL i)

theorem isPrime_span_mk_coord (i : Fin n) (hi : IsDomain (S ⧸ Ideal.span {(p : S), Ch.coord i})) :
    (Ideal.span {Ideal.Quotient.mk (Ideal.span {(p : S)}) (Ch.coord i)}).IsPrime := by
  have e := DoubleQuot.quotQuotEquivQuotSup (Ideal.span {(p : S)}) (Ideal.span {Ch.coord i})
  rw [Ideal.map_span, Set.image_singleton] at e
  rw [Ideal.span_insert] at hi
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact Function.Injective.isDomain e.toRingHom e.injective

theorem prime_or_isUnit_coordinate [Nontrivial (universalRing τL.h τL.tau)] [IsDomain (modP p S)] (i : Fin n)
    (hi : IsDomain (S ⧸ Ideal.span {(p : S), Ch.coord i})) : Prime (coordinate Ch τL i) ∨ IsUnit (coordinate Ch τL i) := by
  haveI := isDomain_localizedRing Ch τL
  set J := Ideal.span {Ideal.Quotient.mk (Ideal.span {(p : S)}) (Ch.coord i)}
  haveI hJ : J.IsPrime := isPrime_span_mk_coord Ch i hi
  have hJ' : (Ideal.map (MvPolynomial.C : modP p S →+* modPPolyRing p n r' nB S) J).IsPrime := by
    rw [← Ideal.Quotient.isDomain_iff_prime]
    have e := (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := PolyVars n r' nB) J).symm
    exact Function.Injective.isDomain e.toRingHom e.injective
  have hmap : Ideal.map (MvPolynomial.C : modP p S →+* modPPolyRing p n r' nB S) J =
      Ideal.span {MvPolynomial.C (Ideal.Quotient.mk (Ideal.span {(p : S)}) (Ch.coord i))} := by
    rw [Ideal.map_span, Set.image_singleton]
  by_cases hd : Disjoint (unitPreimageSubmonoid Ch τL : Set (modPPolyRing p n r' nB S)) (Ideal.map (MvPolynomial.C : modP p S →+* modPPolyRing p n r' nB S) J)
  · left
    have hK := IsLocalization.isPrime_of_isPrime_disjoint (unitPreimageSubmonoid Ch τL) (localizedRing Ch τL) _ hJ' hd
    rw [hmap, Ideal.map_span, Set.image_singleton] at hK
    exact (Ideal.span_singleton_prime (coordinate_ne_zero Ch τL i)).1 hK
  · right
    obtain ⟨m, hm, hmJ⟩ := Set.not_disjoint_iff.1 hd
    rw [hmap, SetLike.mem_coe, Ideal.mem_span_singleton'] at hmJ
    obtain ⟨c, hc⟩ := hmJ
    have hu : IsUnit (algebraMap _ (localizedRing Ch τL) m) := IsLocalization.map_units (localizedRing Ch τL) (⟨m, hm⟩ : unitPreimageSubmonoid Ch τL)
    rw [← hc, map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu

end UniversalQuotientRing

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
