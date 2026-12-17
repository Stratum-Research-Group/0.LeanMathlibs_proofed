import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.LinearIndependentCotangent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpen
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrValuationOfNotIntegralOverIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentPolynomialRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

theorem localRingHom_surjective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (h : Function.Surjective f) (P : Ideal S) [P.IsPrime] :
    Function.Surjective (Localization.localRingHom (P.comap f) P f rfl) := by
  intro y
  obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  obtain ⟨a', rfl⟩ := h a
  obtain ⟨t', ht'⟩ := h t
  have ht'' : t' ∈ (P.comap f).primeCompl := by
    show f t' ∉ P
    rw [ht']
    exact t.2
  refine ⟨IsLocalization.mk' _ a' ⟨t', ht''⟩, ?_⟩
  rw [Localization.localRingHom_mk']
  congr 1
  exact Subtype.ext ht'

theorem linearIndependentCotangent_of_mul_units {B : Type*} [CommRing B] [IsLocalRing B] {c : ℕ} (G H u : Fin c → B)
    (hu : ∀ j, IsUnit (u j)) (hGH : ∀ j, H j = G j * u j) (hG : LinearIndependentCotangent G) : LinearIndependentCotangent H := by
  refine ⟨fun j => by rw [hGH]; exact Ideal.mul_mem_right _ _ (hG.1 j), fun r hr j => ?_⟩
  have := hG.2 (fun j => r j * u j) (by simpa [hGH, mul_comm, mul_left_comm, mul_assoc] using hr) j
  exact (Ideal.mul_unit_mem_iff_mem _ (hu j)).mp this

theorem exists_notMem_forall_mul_mem_span_of_map_le {P : Type*} [CommRing P] [IsNoetherianRing P] (K : Ideal P) {c : ℕ}
    (a : Fin c → P) (z : Ideal P) [z.IsPrime]
    (hle : K.map (algebraMap P (Localization.AtPrime z)) ≤
      (Ideal.span (Set.range a)).map (algebraMap P (Localization.AtPrime z))) :
    ∃ s ∉ z, ∀ x ∈ K, s * x ∈ Ideal.span (Set.range a) := by
  classical
  set J : Ideal P := Ideal.span (Set.range a)
  have ht : ∀ g ∈ K, ∃ t ∉ z, t * g ∈ J := by
    intro g hg
    obtain ⟨⟨x, m'⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff z.primeCompl _).mp
      (hle (Ideal.mem_map_of_mem _ hg))
    rw [← map_mul] at h
    obtain ⟨c', hc'⟩ := (IsLocalization.eq_iff_exists z.primeCompl (Localization.AtPrime z)).mp h
    refine ⟨c'.1 * m'.1, fun hc => (Ideal.IsPrime.mem_or_mem ‹_› hc).elim c'.2 m'.2, ?_⟩
    have : (c' : P) * x.1 ∈ J := J.mul_mem_left _ x.2
    rw [← hc'] at this
    convert this using 1
    ring
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian K : K.FG)
  choose t ht1 ht2 using fun g : T => ht g (hT ▸ Ideal.subset_span g.2)
  refine ⟨∏ g : T, t g, fun h => ?_, ?_⟩
  · have : (∏ g : T, t g) ∈ z.primeCompl := prod_mem (fun g _ => ht1 g)
    exact this h
  · have : K ≤ J.colon (Ideal.span {∏ g : T, t g}) := by
      rw [← hT, Ideal.span_le]
      intro g hg
      refine Submodule.mem_colon_span_singleton.mpr ?_
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ (⟨g, hg⟩ : T))
      have := J.mul_mem_left k (ht2 ⟨g, hg⟩)
      rw [smul_eq_mul, hk]
      convert this using 1
      ring
    intro x hx
    have := Submodule.mem_colon_span_singleton.mp (this hx)
    rw [smul_eq_mul] at this
    rw [mul_comm]
    exact this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus
