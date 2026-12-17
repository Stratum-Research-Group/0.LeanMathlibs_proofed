import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RegularParametersCotangent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent

open IsLocalRing

universe u

section
variable {R B : Type u} [CommRing R] [IsLocalRing R] [CommRing B] [IsRegularLocalRing B]

theorem mem_span_and_map_comap_span_eq (f : R →+* B) (hprime : ∀ Q : Ideal R, Q.IsPrime → (Q.map f).IsPrime)
    (g : R) {s : ℕ} (x : Fin s → B) (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x)
    (hrad : (Ideal.span {f g}).radical = (Ideal.span {∏ l, x l}).radical) (l : Fin s) :
    f g ∈ Ideal.span {x l} ∧ ((Ideal.span {x l}).comap f).map f = Ideal.span {x l} := by
  classical
  obtain ⟨hp, hnd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x hx
  have hPl : (Ideal.span {x l}).IsPrime := (Ideal.span_singleton_prime (hp l).ne_zero).2 (hp l)
  have hprod_mem : ∀ J : Ideal B, J.IsPrime → f g ∈ J → ∃ l', x l' ∈ J := by
    intro J hJ hg
    have h1 : (Ideal.span {f g}).radical ≤ J :=
      (Ideal.IsPrime.radical_le_iff hJ).2 ((Ideal.span_singleton_le_iff_mem J).2 hg)
    rw [hrad] at h1
    have h2 : ∏ l, x l ∈ J := h1 (Ideal.le_radical (Ideal.mem_span_singleton_self _))
    obtain ⟨l', -, hl'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hJ)).1 h2
    exact ⟨l', hl'⟩
  have hg : f g ∈ Ideal.span {x l} := by
    have h1 : (Ideal.span {∏ l, x l}).radical ≤ Ideal.span {x l} :=
      (Ideal.IsPrime.radical_le_iff hPl).2 ((Ideal.span_singleton_le_iff_mem _).2
        (Ideal.mem_span_singleton.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))))
    rw [← hrad] at h1
    exact h1 (Ideal.le_radical (Ideal.mem_span_singleton_self _))
  refine ⟨hg, le_antisymm Ideal.map_comap_le ?_⟩
  have hq : ((Ideal.span {x l}).comap f).IsPrime := Ideal.comap_isPrime f _
  have hQ := hprime _ hq
  obtain ⟨l', hl'⟩ := hprod_mem _ hQ (Ideal.mem_map_of_mem f (Ideal.mem_comap.2 hg))
  have hle : x l' ∈ Ideal.span {x l} := Ideal.map_comap_le hl'
  have hll : l' = l := by
    by_contra hne
    exact hnd l l' (Ne.symm hne) (Ideal.mem_span_singleton.1 hle)
  subst hll
  exact (Ideal.span_singleton_le_iff_mem _).2 hl'

theorem exists_span_eq_prod_pow_of_map_radical_eq (f : R →+* B) (hloc : (maximalIdeal B).comap f = maximalIdeal R)
    (hprime : ∀ Q : Ideal R, Q.IsPrime → (Q.map f).IsPrime)
    (hcm : ∀ I : Ideal R, (I.map f).comap f = I)
    (hprinc : ∀ I : Ideal R, (I.map f).IsPrincipal → I.IsPrincipal)
    (g : R) {s : ℕ} (x : Fin s → B) (hx : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x)
    (hrad : (Ideal.span {f g}).radical = (Ideal.span {∏ l, x l}).radical) :
    ∃ (t : Fin s → R) (α : Fin s → ℕ), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters t ∧ (∀ l, 1 ≤ α l) ∧
      Ideal.span {g} = Ideal.span {∏ l, t l ^ α l} := by
  classical
  obtain ⟨hp, hnd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters x hx
  have hkey := mem_span_and_map_comap_span_eq f hprime g x hx hrad
  have hpr : ∀ l, ((Ideal.span {x l}).comap f).IsPrincipal := fun l =>
    hprinc _ (by rw [(hkey l).2]; exact ⟨⟨x l, rfl⟩⟩)
  set t : Fin s → R := fun l => Submodule.IsPrincipal.generator ((Ideal.span {x l}).comap f) with htdef
  have ht : ∀ l, Ideal.span {t l} = (Ideal.span {x l}).comap f := fun l =>
    Ideal.span_singleton_generator _
  have hft : ∀ l, Ideal.span {f (t l)} = Ideal.span {x l} := fun l => by
    rw [← Set.image_singleton, ← Ideal.map_span, ht, (hkey l).2]
  have hass : ∀ l, Associated (f (t l)) (x l) := fun l =>
    Ideal.span_singleton_eq_span_singleton.1 (hft l)
  choose u hu using hass
  have hfx : ∀ l, f (t l) = ((u l)⁻¹ : Bˣ) * x l := fun l => by
    rw [← hu l, mul_comm (f (t l)), ← mul_assoc, Units.inv_mul, one_mul]
  have hmB : Ideal.map f (maximalIdeal R) ≤ maximalIdeal B :=
    Ideal.map_le_iff_le_comap.2 (by rw [hloc])
  obtain ⟨hxm, hxc⟩ := (isPartOfRegularSystemOfParameters_iff_mem_maximalIdeal_sq x).1 hx
  have htm : ∀ l, t l ∈ maximalIdeal R := fun l => by
    rw [← hloc]
    have : t l ∈ Ideal.span {t l} := Ideal.mem_span_singleton_self _
    rw [ht] at this
    exact Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 (hxm l)) this
  have hT : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters t := by
    refine (isPartOfRegularSystemOfParameters_iff_mem_maximalIdeal_sq t).2 ⟨htm, fun c hc l => ?_⟩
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
  have hxr : ∏ l, x l ∈ (Ideal.span {f g}).radical := by
    rw [hrad]; exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := hxr
  have hdvd : f g ∣ ∏ l, x l ^ (fun _ => n) l := by
    rw [Finset.prod_pow]; exact Ideal.mem_span_singleton.1 hn
  obtain ⟨μ, w, hw, hgw, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial B s x (fun _ => n) (f g) hx hdvd
  have hμ : ∀ l, 1 ≤ μ l := by
    intro l
    by_contra h0
    have h0' : μ l = 0 := by omega
    have hd : x l ∣ w * ∏ j, x j ^ μ j := by
      rw [← hgw]; exact Ideal.mem_span_singleton.1 (hkey l).1
    rcases (hp l).dvd_or_dvd hd with h | h
    · exact (hp l).not_isUnit (isUnit_of_dvd_unit h hw)
    · obtain ⟨j, -, hj⟩ := ((hp l).dvd_finsetProd_iff _).1 h
      by_cases hjl : j = l
      · subst hjl
        rw [h0', pow_zero] at hj
        exact (hp j).not_isUnit (isUnit_of_dvd_one hj)
      · exact hnd l j (Ne.symm hjl) ((hp l).dvd_of_dvd_pow hj)
  refine ⟨t, μ, hT, hμ, ?_⟩
  have hA : Associated (f (∏ l, t l ^ μ l)) (∏ l, x l ^ μ l) := by
    rw [map_prod]
    refine Associated.prod _ _ _ (fun l _ => ?_)
    rw [map_pow]
    exact (show Associated (f (t l)) (x l) from ⟨u l, hu l⟩).pow_pow
  have hsp : Ideal.span {f g} = Ideal.span {f (∏ l, t l ^ μ l)} := by
    rw [hgw, Ideal.span_singleton_mul_left_unit hw, Ideal.span_singleton_eq_span_singleton.2 hA]
  rw [← hcm (Ideal.span {g}), ← hcm (Ideal.span {∏ l, t l ^ μ l}), Ideal.map_span, Ideal.map_span,
    Set.image_singleton, Set.image_singleton, hsp]

end

end AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
