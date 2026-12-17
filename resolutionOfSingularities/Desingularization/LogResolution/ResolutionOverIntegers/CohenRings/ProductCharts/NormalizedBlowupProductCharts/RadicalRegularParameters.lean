import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialExponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RegularParametersCotangent
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

namespace SimpleNormalCrossingsPolynomialLocalization

open IsLocalRing

theorem radical_map_le_of_radical_eq {R B : Type*} [CommRing R] [CommRing B] (f : R →+* B) {I J : Ideal R}
    (h : I.radical = J.radical) : (I.map f).radical ≤ (J.map f).radical := by
  refine Ideal.radical_le_radical_iff.2 (Ideal.map_le_iff_le_comap.2 ?_)
  refine le_trans Ideal.le_radical ?_
  rw [h, Ideal.comap_radical]
  exact Ideal.radical_mono Ideal.le_comap_map

theorem radical_map_eq_of_radical_eq {R B : Type*} [CommRing R] [CommRing B] (f : R →+* B) {I J : Ideal R}
    (h : I.radical = J.radical) : (I.map f).radical = (J.map f).radical :=
  le_antisymm (radical_map_le_of_radical_eq f h) (radical_map_le_of_radical_eq f h.symm)

section
variable {R B : Type u} [CommRing R] [IsLocalRing R] [CommRing B] [IsRegularLocalRing B]

theorem exists_isPartOfRegularSystemOfParameters_of_radical_map (f : R →+* B) (hloc : (maximalIdeal B).comap f = maximalIdeal R)
    (hprime : ∀ Q : Ideal R, Q.IsPrime → (Q.map f).IsPrime)
    (hcm : ∀ I : Ideal R, (I.map f).comap f = I)
    (hprinc : ∀ I : Ideal R, (I.map f).IsPrincipal → I.IsPrincipal)
    (I : Ideal R) {s : ℕ} (x : Fin s → B) (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x)
    (hrad : (I.map f).radical = (Ideal.span {∏ l, x l}).radical) :
    ∃ t : Fin s → R, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters t ∧ I.radical = (Ideal.span {∏ l, t l}).radical := by
  classical
  obtain ⟨hp, hnd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x hx
  have hkey : ∀ l, ((Ideal.span {x l}).comap f).map f = Ideal.span {x l} := by
    intro l
    have hPl : (Ideal.span {x l}).IsPrime := (Ideal.span_singleton_prime (hp l).ne_zero).2 (hp l)
    have hIl : I.map f ≤ Ideal.span {x l} := by
      refine le_trans Ideal.le_radical ?_
      rw [hrad]
      exact (Ideal.IsPrime.radical_le_iff hPl).2 ((Ideal.span_singleton_le_iff_mem _).2
        (Ideal.mem_span_singleton.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))))
    refine le_antisymm Ideal.map_comap_le ?_
    have hq : ((Ideal.span {x l}).comap f).IsPrime := Ideal.comap_isPrime f _
    have hQ := hprime _ hq
    have hIq : I ≤ (Ideal.span {x l}).comap f := Ideal.map_le_iff_le_comap.1 hIl
    have h1 : (I.map f).radical ≤ ((Ideal.span {x l}).comap f).map f :=
      (Ideal.IsPrime.radical_le_iff hQ).2 (Ideal.map_mono hIq)
    rw [hrad] at h1
    have h2 : ∏ l, x l ∈ ((Ideal.span {x l}).comap f).map f :=
      h1 (Ideal.le_radical (Ideal.mem_span_singleton_self _))
    obtain ⟨l', -, hl'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQ)).1 h2
    have hle : x l' ∈ Ideal.span {x l} := Ideal.map_comap_le hl'
    have hll : l' = l := by
      by_contra hne
      exact hnd l l' (Ne.symm hne) (Ideal.mem_span_singleton.1 hle)
    subst hll
    exact (Ideal.span_singleton_le_iff_mem _).2 hl'
  have hpr : ∀ l, ((Ideal.span {x l}).comap f).IsPrincipal := fun l =>
    hprinc _ (by rw [hkey l]; exact ⟨⟨x l, rfl⟩⟩)
  set t : Fin s → R := fun l => Submodule.IsPrincipal.generator ((Ideal.span {x l}).comap f) with htdef
  have ht : ∀ l, Ideal.span {t l} = (Ideal.span {x l}).comap f := fun l =>
    Ideal.span_singleton_generator _
  have hft : ∀ l, Ideal.span {f (t l)} = Ideal.span {x l} := fun l => by
    rw [← Set.image_singleton, ← Ideal.map_span, ht, hkey l]
  have hass : ∀ l, Associated (f (t l)) (x l) := fun l => Ideal.span_singleton_eq_span_singleton.1 (hft l)
  choose u hu using hass
  have hfx : ∀ l, f (t l) = ((u l)⁻¹ : Bˣ) * x l := fun l => by
    rw [← hu l, mul_comm (f (t l)), ← mul_assoc, Units.inv_mul, one_mul]
  have hmB : Ideal.map f (maximalIdeal R) ≤ maximalIdeal B := Ideal.map_le_iff_le_comap.2 (by rw [hloc])
  obtain ⟨hxm, hxc⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent.isPartOfRegularSystemOfParameters_iff_mem_maximalIdeal_sq x).1 hx
  have htm : ∀ l, t l ∈ maximalIdeal R := fun l => by
    rw [← hloc]
    have : t l ∈ Ideal.span {t l} := Ideal.mem_span_singleton_self _
    rw [ht] at this
    exact Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 (hxm l)) this
  have hT : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters t := by
    refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent.isPartOfRegularSystemOfParameters_iff_mem_maximalIdeal_sq t).2 ⟨htm, fun c hc l => ?_⟩
    have h1 : f (∑ l, c l * t l) ∈ maximalIdeal B ^ 2 := by
      have := Ideal.mem_map_of_mem f hc
      rw [Ideal.map_pow] at this
      exact Ideal.pow_right_mono hmB 2 this
    have h2 : f (∑ l, c l * t l) = ∑ l, (f (c l) * (((u l)⁻¹ : Bˣ) : B)) * x l := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [map_mul, hfx, mul_assoc]
    rw [h2] at h1
    have h3 := hxc _ h1 l
    have h4 : f (c l) ∈ maximalIdeal B := by
      have := Ideal.mul_mem_right ((u l : B)) _ h3
      rwa [mul_assoc, Units.inv_mul, mul_one] at this
    rw [← hloc]; exact h4
  refine ⟨t, hT, ?_⟩
  have hmap : (Ideal.span {∏ l, t l}).map f = Ideal.span {∏ l, x l} := by
    rw [Ideal.map_span, Set.image_singleton, map_prod]
    exact Ideal.span_singleton_eq_span_singleton.2 (Associated.prod _ _ _ (fun l _ => ⟨u l, hu l⟩))
  calc I.radical = ((I.map f).comap f).radical := by rw [hcm]
    _ = ((I.map f).radical).comap f := (Ideal.comap_radical _ _).symm
    _ = (((Ideal.span {∏ l, t l}).map f).radical).comap f := by rw [hrad, hmap]
    _ = (((Ideal.span {∏ l, t l}).map f).comap f).radical := Ideal.comap_radical _ _
    _ = (Ideal.span {∏ l, t l}).radical := by rw [hcm]

end

end SimpleNormalCrossingsPolynomialLocalization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
