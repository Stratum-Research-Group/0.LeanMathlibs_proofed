import Desingularization.FunctorialResolution.OpennessOfRegularLocus.FiniteTypeAlgebras
import Desingularization.FunctorialResolution.RegularLocus
import Desingularization.FunctorialResolution.RegularParameterNeighborhoods.QuotientRegularity
import Desingularization.FunctorialResolution.RegularParameterNeighborhoods.Saturation
import Desingularization.FunctorialResolution.RegularityAndDifferentials.FreeDifferentials
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Mathlib
namespace Desingularization.FunctorialResolution.RegularParameterNeighborhoods.PrimeLoci
open IsLocalRing

section

universe u

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_comap_quotient_mk_eq {A : Type*} [CommRing A] (P : Ideal A) (q : PrimeSpectrum A) (h : P ≤ q.asIdeal) :
    ∃ Q : PrimeSpectrum (A ⧸ P), PrimeSpectrum.comap (Ideal.Quotient.mk P) Q = q := by
  refine ⟨⟨q.asIdeal.map (Ideal.Quotient.mk P), Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact h)⟩, ?_⟩
  ext1
  simp only [PrimeSpectrum.comap_asIdeal]
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
  have hbot : Ideal.comap (Ideal.Quotient.mk P) ⊥ = P := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  rw [hbot, sup_eq_left.mpr h]

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_prime_locus_of_parameter_subset {k : Type u} [Field k] [PerfectField k] {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (p : PrimeSpectrum A) (Lp : Type*) [CommRing Lp] [Algebra A Lp]
    [IsLocalization.AtPrime Lp p.asIdeal] [IsLocalRing Lp] {m : ℕ} (z : Fin m → A)
    (hgen : Ideal.span (Set.range (fun i => algebraMap A Lp (z i))) = maximalIdeal Lp)
    (hdim : ringKrullDim Lp = m) (T : Finset (Fin m)) :
    ∃ (P : Ideal A) (s : A) (O : Set (PrimeSpectrum A)), P.IsPrime ∧ Ideal.span (z '' T) ≤ P ∧
      s ∉ p.asIdeal ∧ (∀ x ∈ P, s * x ∈ Ideal.span (z '' T)) ∧ (∀ a, a ∉ T → z a ∉ P) ∧ IsOpen O ∧ p ∈ O ∧
      ∀ q ∈ O, P ≤ q.asIdeal → ∀ (L : Type u) [CommRing L] [Algebra A L] [IsLocalization.AtPrime L q.asIdeal],
        IsRegularLocalRing (L ⧸ P.map (algebraMap A L)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing Lp := IsLocalization.isNoetherianRing p.asIdeal.primeCompl Lp inferInstance
  set w : Fin m → Lp := fun i => algebraMap A Lp (z i) with hw
  obtain ⟨hreg, -⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.isRegularLocalRing_quotient_span_parameters w hgen hdim T
  set J := Ideal.span (z '' ↑T) with hJdef
  have hmapJ : J.map (algebraMap A Lp) = Ideal.span (w '' ↑T) := by
    rw [hJdef, Ideal.map_span, ← Set.image_comp]
    rfl
  have hprime : (J.map (algebraMap A Lp)).IsPrime := by
    rw [hmapJ]
    have : IsDomain (Lp ⧸ Ideal.span (w '' ↑T)) := _root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
    exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  set P := (J.map (algebraMap A Lp)).comap (algebraMap A Lp) with hPdef
  obtain ⟨hPp, hJP, hPle⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.saturation_isPrime_and_bounds p.asIdeal Lp J hprime
  obtain ⟨s, hs, hsP⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_uniform_saturation_multiplier p.asIdeal Lp J
  have : P.IsPrime := hPp
  have : IsReduced (A ⧸ P) := inferInstance
  have : Algebra.FiniteType k (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ_surjective k P)
  have hO := _root_.Desingularization.FunctorialResolution.OpennessOfRegularLocus.isOpen_regularLocus_of_finiteType _root_.Desingularization.FunctorialResolution.RegularityAndDifferentials.regular_iff_free_differentials k (A ⧸ P)
  have hemb := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective
  obtain ⟨O, hOo, hOeq⟩ := hemb.isInducing.isOpen_iff.mp hO
  refine ⟨P, s, O, hPp, hJP, hs, hsP, ?_, hOo, ?_, ?_⟩
  · intro a ha hza
    have hmem : w a ∈ Ideal.span (w '' ↑T) := hmapJ ▸ (Ideal.mem_comap.mp hza)
    exact _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.parameter_not_mem_span_others w hgen hdim T a ha hmem
  · obtain ⟨Q, hQ⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_comap_quotient_mk_eq P p hPle
    rw [← hQ]
    show Q ∈ PrimeSpectrum.comap (Ideal.Quotient.mk P) ⁻¹' O
    rw [hOeq]
    show IsRegularLocalRing (Localization.AtPrime Q.asIdeal)
    obtain ⟨e⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.nonempty_quotient_localization_equiv P p.asIdeal Q (congrArg PrimeSpectrum.asIdeal hQ) Lp
    have hJq : J.map (algebraMap A Lp) = P.map (algebraMap A Lp) :=
      (_root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.le_and_map_eq_of_saturation_multiplier J P p.asIdeal s hs hsP hJP (hJP.trans hPle) Lp).2
    have e2 : Lp ⧸ Ideal.span (w '' ↑T) ≃+* Lp ⧸ P.map (algebraMap A Lp) :=
      Ideal.quotEquivOfEq (hmapJ.symm.trans hJq)
    exact IsRegularLocalRing.of_ringEquiv (e2.trans e)
  · intro q hq hPq L _ _ _
    obtain ⟨Q, hQ⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_comap_quotient_mk_eq P q hPq
    have hQO : Q ∈ PrimeSpectrum.comap (Ideal.Quotient.mk P) ⁻¹' O := by
      show PrimeSpectrum.comap (Ideal.Quotient.mk P) Q ∈ O
      rw [hQ]
      exact hq
    rw [hOeq] at hQO
    have : IsRegularLocalRing (Localization.AtPrime Q.asIdeal) := hQO
    obtain ⟨e⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.nonempty_quotient_localization_equiv P q.asIdeal Q (congrArg PrimeSpectrum.asIdeal hQ) L
    exact IsRegularLocalRing.of_ringEquiv e.symm

end

end Desingularization.FunctorialResolution.RegularParameterNeighborhoods.PrimeLoci
