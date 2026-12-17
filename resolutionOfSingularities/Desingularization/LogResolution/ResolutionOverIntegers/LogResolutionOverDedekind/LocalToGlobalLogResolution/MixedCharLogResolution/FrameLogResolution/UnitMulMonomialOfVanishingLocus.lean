import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentSetting
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrimeRegularParameters

theorem prime_of_mem_maximalIdeal_of_notMem_sq {A : Type u} [CommRing A] [IsRegularLocalRing A] {x : A}
    (hx : x ∈ maximalIdeal A) (hx2 : x ∉ maximalIdeal A ^ 2) : Prime x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (Submodule.zero_mem _)
  haveI := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hx hx2
  have hdom : IsDomain (A ⧸ Ideal.span ({x} : Set A)) := inferInstance
  exact (Ideal.span_singleton_prime hx0).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hdom)

theorem prime_of_isPartOfRegularSystemOfParameters {A : Type u} [CommRing A] [IsRegularLocalRing A] {r : ℕ} (x : Fin r → A)
    (hx : IsPartOfRegularSystemOfParameters A x) (l : Fin r) : Prime (x l) := by
  obtain ⟨n, t, ht⟩ := hx
  have hI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus.independentInCotangent_of_isRegularParameterSystem _ ht
  have hm : x l ∈ maximalIdeal A := by
    have := hI.1 (Fin.castAdd n l)
    simpa [Fin.append_left] using this
  refine prime_of_mem_maximalIdeal_of_notMem_sq hm ?_
  intro hsq
  have h1 := hI.2 (Pi.single (Fin.castAdd n l) 1) (by
    rw [Finset.sum_eq_single (Fin.castAdd n l)]
    · simpa [Fin.append_left] using hsq
    · intro b _ hb
      simp [hb]
    · simp) (Fin.castAdd n l)
  simp at h1

theorem exists_eq_mul_prod_pow_not_dvd {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] :
    ∀ {r : ℕ} (x : Fin r → A), (∀ l, Prime (x l)) → ∀ g : A, g ≠ 0 →
      ∃ (γ : Fin r → ℕ) (h : A), g = h * ∏ l, x l ^ γ l ∧ ∀ l, ¬ x l ∣ h
  | 0, x, _, g, _ => ⟨Fin.elim0, g, by simp, fun l => Fin.elim0 l⟩
  | r + 1, x, hx, g, hg => by
    obtain ⟨γ', h', hgh, hnd⟩ := exists_eq_mul_prod_pow_not_dvd (fun l => x l.succ) (fun l => hx l.succ) g hg
    have hh' : h' ≠ 0 := by
      rintro rfl
      exact hg (by simpa using hgh)
    obtain ⟨k, h, hn0, hhk⟩ := WfDvdMonoid.max_power_factor hh' (hx 0).irreducible
    refine ⟨Fin.cons k γ', h, ?_, ?_⟩
    · rw [Fin.prod_univ_succ, hgh, hhk]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · intro l
      refine Fin.cases hn0 (fun l hd => hnd l ?_) l
      exact hd.trans ⟨x 0 ^ k, by rw [hhk]; ring⟩

theorem isUnit_of_not_dvd_of_prod_mem_radical {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] {r : ℕ}
    (x : Fin r → A) (hx : ∀ l, Prime (x l)) (h : A) (hnd : ∀ l, ¬ x l ∣ h)
    (hrad : (∏ l, x l) ∈ (Ideal.span {h}).radical) : IsUnit h := by
  by_contra hu
  have hm : Ideal.span {h} ≤ maximalIdeal A :=
    (Ideal.span_singleton_le_iff_mem _).mpr ((mem_maximalIdeal h).mpr hu)
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le hm
  have hPp : P.IsPrime := hP.1.1
  have hprod : (∏ l, x l) ∈ P := (hPp.radical_le_iff.mpr hP.1.2) hrad
  obtain ⟨l, -, hl⟩ := (Ideal.IsPrime.prod_mem_iff (p := P)).mp hprod
  have hle : Ideal.span {x l} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr hl
  haveI : (Ideal.span {x l}).IsPrime := (Ideal.span_singleton_prime (hx l).ne_zero).mpr (hx l)
  rcases hle.lt_or_eq with hlt | heq
  · have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h2 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {h}) P hP
    have h0 : (Ideal.span {x l}).height = 0 := by
      generalize (Ideal.span {x l}).height = a at h1
      induction a using ENat.recTopCoe with
      | top =>
        simp at h1
        rw [h1] at h2
        simp at h2
      | coe n =>
        have := h1.trans h2
        norm_cast at this ⊢
        omega
    rw [Ideal.height_eq_zero_iff_eq_bot, Ideal.span_singleton_eq_bot] at h0
    exact (hx l).ne_zero h0
  · have : h ∈ Ideal.span {x l} := heq ▸ hP.1.2 (Ideal.mem_span_singleton_self h)
    exact hnd l (Ideal.mem_span_singleton.mp this)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrimeRegularParameters

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrimeRegularParameters

theorem unitMulMonomialOfVanishingLocusInParameters : UnitMulMonomialOfVanishingLocusInParameters.{u} := by
  intro A _ _ hreg r x hx g hg hrad
  haveI := hreg
  have hpr := prime_of_isPartOfRegularSystemOfParameters x hx
  obtain ⟨γ, h, hgh, hnd⟩ := exists_eq_mul_prod_pow_not_dvd x hpr g hg
  have hrad' : (∏ l, x l) ∈ (Ideal.span {h}).radical :=
    Ideal.radical_mono ((Ideal.span_singleton_le_span_singleton).mpr ⟨_, hgh⟩) hrad
  have hu := isUnit_of_not_dvd_of_prod_mem_radical x hpr h hnd hrad'
  exact ⟨γ, hu.unit, by rw [hgh]; rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
