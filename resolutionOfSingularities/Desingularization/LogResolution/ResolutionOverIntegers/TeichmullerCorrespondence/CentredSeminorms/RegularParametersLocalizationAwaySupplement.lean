import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.LogChartLocalizationAwaySupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.RegularParametersLocalizationAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.RegularParametersLocalizationAwaySupplement
section
open IsLocalRing
universe u

section
variable {S' : Type u} [CommRing S'] {h : S'} {P : S'} {P2 : Localization.Away h}
  (hP : algebraMap S' (Localization.Away h) P = P2) {z : Ideal S'} (hz : z.IsPrime) (hh : h ∉ z) (hPz : P ∈ z)

include hz hh in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.algebraMap_mem_map_localizationAway_iff (s : S') : algebraMap S' (Localization.Away h) s ∈ z.map (algebraMap S' (Localization.Away h)) ↔ s ∈ z := by
  have e := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h) (Localization.Away h) hz (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.disjoint_powers_of_not_mem h z hz hh)
  rw [← Ideal.mem_comap]
  exact Iff.of_eq (congrArg (s ∈ ·) e)

include hz hh in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPrime_map_localizationAway : (z.map (algebraMap S' (Localization.Away h))).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) _ z hz (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.disjoint_powers_of_not_mem h z hz hh)

include hP hPz in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.span_singleton_le_map_localizationAway : Ideal.span {P2} ≤ z.map (algebraMap S' (Localization.Away h)) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, ← hP]
  exact Ideal.mem_map_of_mem _ hPz

include hz hh hP hPz in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPrime_map_quotient_map_localizationAway : ((z.map (algebraMap S' (Localization.Away h))).map (Ideal.Quotient.mk (Ideal.span {P2}))).IsPrime := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPrime_map_localizationAway hz hh
  refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.span_singleton_le_map_localizationAway hP hPz

include hP hPz in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_mem_map_quotient_iff_mem_map (y : Localization.Away h) :
    Ideal.Quotient.mk (Ideal.span {P2}) y ∈ (z.map (algebraMap S' (Localization.Away h))).map
      (Ideal.Quotient.mk (Ideal.span {P2})) ↔ y ∈ z.map (algebraMap S' (Localization.Away h)) :=
  Ideal.mem_quotient_iff_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.span_singleton_le_map_localizationAway hP hPz)

include hP hPz hz hh in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_algebraMap_mem_map_quotient_iff (s : S') :
    Ideal.Quotient.mk (Ideal.span {P2}) (algebraMap S' _ s) ∈ (z.map (algebraMap S' (Localization.Away h))).map
      (Ideal.Quotient.mk (Ideal.span {P2})) ↔ s ∈ z := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_mem_map_quotient_iff_mem_map hP hPz, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.algebraMap_mem_map_localizationAway_iff hz hh]

include hPz in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_mem_map_quotient_iff (s : S') : Ideal.Quotient.mk (Ideal.span {P}) s ∈ z.map (Ideal.Quotient.mk (Ideal.span {P})) ↔ s ∈ z :=
  Ideal.mem_quotient_iff_mem (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hPz)

include hP in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.span_singleton_le_comap_localizationAway : Ideal.span {P} ≤ (Ideal.span {P2}).comap (algebraMap S' (Localization.Away h)) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, hP]
  exact Ideal.mem_span_singleton_self _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.exists_mul_algebraMap_pow_eq (x : Localization.Away h) : ∃ (a : S') (k : ℕ),
    x * algebraMap S' _ (h ^ k) = algebraMap S' _ a := by
  obtain ⟨⟨s, m⟩, e⟩ := IsLocalization.surj (Submonoid.powers h) x
  obtain ⟨k, hk⟩ := m.2
  have hk' : h ^ k = (m : S') := hk
  exact ⟨s, k, by rw [hk']; exact e⟩

include hz hh in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.pow_not_mem (k : ℕ) : h ^ k ∉ z := fun hm => hh (hz.mem_of_pow_mem k hm)
end

section
variable {S' : Type u} [CommRing S'] {h : S'} {P : S'} {P2 : Localization.Away h}
  (hP : algebraMap S' (Localization.Away h) P = P2) {z : Ideal S'} (hz : z.IsPrime) (hh : h ∉ z) (hPz : P ∈ z)

include hP hz hh hPz in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.exists_ringEquiv_localizationAtPrime_quotient [hzb : (z.map (Ideal.Quotient.mk (Ideal.span {P}))).IsPrime]
    [hzb2 : ((z.map (algebraMap S' (Localization.Away h))).map (Ideal.Quotient.mk (Ideal.span {P2}))).IsPrime] :
    ∃ E : Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {P}))) ≃+*
      Localization.AtPrime ((z.map (algebraMap S' (Localization.Away h))).map (Ideal.Quotient.mk (Ideal.span {P2}))),
    ∀ s : S', E (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {P}) s)) =
      algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {P2}) (algebraMap S' (Localization.Away h) s)) := by
  set z1 := z.map (Ideal.Quotient.mk (Ideal.span {P}))
  set z2 := (z.map (algebraMap S' (Localization.Away h))).map (Ideal.Quotient.mk (Ideal.span {P2}))
  let φ := Ideal.quotientMap (Ideal.span {P2}) (algebraMap S' (Localization.Away h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.span_singleton_le_comap_localizationAway hP)
  letI : Algebra (S' ⧸ Ideal.span {P}) (Localization.AtPrime z2) := ((algebraMap _ _).comp φ).toAlgebra
  have hφ : ∀ s, algebraMap (S' ⧸ Ideal.span {P}) (Localization.AtPrime z2) (Ideal.Quotient.mk _ s) =
      algebraMap _ (Localization.AtPrime z2) (Ideal.Quotient.mk (Ideal.span {P2}) (algebraMap S' _ s)) := fun s => rfl
  have hpow : ∀ (y : Localization.Away h) (b : S') (l : ℕ), y * algebraMap S' _ (h ^ l) = algebraMap S' _ b →
      b ∈ z → y ∈ z.map (algebraMap S' (Localization.Away h)) := by
    intro y b l eb hb
    have : y * algebraMap S' _ (h ^ l) ∈ z.map (algebraMap S' (Localization.Away h)) :=
      eb ▸ Ideal.mem_map_of_mem _ hb
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPrime_map_localizationAway hz hh).mem_or_mem this).resolve_right fun hm => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.pow_not_mem hz hh l ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.algebraMap_mem_map_localizationAway_iff hz hh _).1 hm)
  haveI : IsLocalization z1.primeCompl (Localization.AtPrime z2) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hs : s ∉ z := fun hs => hy ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_mem_map_quotient_iff hPz s).2 hs)
      show IsUnit (algebraMap (S' ⧸ Ideal.span {P}) (Localization.AtPrime z2) (Ideal.Quotient.mk _ s))
      rw [hφ]
      exact IsLocalization.map_units (Localization.AtPrime z2)
        (⟨_, fun hm => hs ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_algebraMap_mem_map_quotient_iff hP hz hh hPz s).1 hm)⟩ : z2.primeCompl)
    · intro w
      obtain ⟨⟨x2, y2⟩, e⟩ := IsLocalization.surj z2.primeCompl w
      obtain ⟨a2, rfl⟩ := Ideal.Quotient.mk_surjective x2
      obtain ⟨b2, hb2⟩ := Ideal.Quotient.mk_surjective (y2 : Localization.Away h ⧸ Ideal.span {P2})
      obtain ⟨a, k, ea⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.exists_mul_algebraMap_pow_eq a2
      obtain ⟨b, l, eb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.exists_mul_algebraMap_pow_eq b2
      have hb : b ∉ z := by
        intro hb
        apply y2.2
        show (y2 : Localization.Away h ⧸ Ideal.span {P2}) ∈ z2
        rw [← hb2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_mem_map_quotient_iff_mem_map hP hPz]
        exact hpow b2 b l eb hb
      refine ⟨(Ideal.Quotient.mk _ (a * h ^ l), ⟨Ideal.Quotient.mk _ (b * h ^ k), ?_⟩), ?_⟩
      · show Ideal.Quotient.mk _ (b * h ^ k) ∉ z1
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_mem_map_quotient_iff hPz]
        exact fun hm => (hz.mem_or_mem hm).elim hb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.pow_not_mem hz hh k)
      · show w * algebraMap (S' ⧸ Ideal.span {P}) (Localization.AtPrime z2) (Ideal.Quotient.mk _ (b * h ^ k)) =
          algebraMap (S' ⧸ Ideal.span {P}) (Localization.AtPrime z2) (Ideal.Quotient.mk _ (a * h ^ l))
        rw [hφ, hφ, map_mul (algebraMap S' (Localization.Away h)) b, map_mul (algebraMap S' (Localization.Away h)) a,
          ← eb, ← ea]
        simp only [map_mul]
        rw [hb2, ← e]
        ring
    · intro x y hxy
      obtain ⟨s1, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨s2, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hφ, hφ] at hxy
      obtain ⟨c2, hc2⟩ := IsLocalization.exists_of_eq (M := z2.primeCompl) hxy
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (c2 : Localization.Away h ⧸ Ideal.span {P2})
      obtain ⟨cc, e, ecc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.exists_mul_algebraMap_pow_eq c
      have hcc : cc ∉ z := by
        intro hm
        apply c2.2
        show (c2 : Localization.Away h ⧸ Ideal.span {P2}) ∈ z2
        rw [← hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_mem_map_quotient_iff_mem_map hP hPz]
        exact hpow c cc e ecc hm
      rw [← hc, ← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub, ← map_sub, Ideal.mem_span_singleton'] at hc2
      obtain ⟨t, ht⟩ := hc2
      obtain ⟨tt, f, ett⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.exists_mul_algebraMap_pow_eq t
      have key : algebraMap S' (Localization.Away h) (cc * (s1 - s2) * h ^ f) =
          algebraMap S' (Localization.Away h) (tt * h ^ e * P) := by
        rw [map_mul, map_mul, ← ecc, map_mul, map_mul, ← ett, hP]
        linear_combination (-(algebraMap S' (Localization.Away h) (h ^ e) *
          algebraMap S' (Localization.Away h) (h ^ f))) * ht
      obtain ⟨⟨m, N, hN⟩, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers h) key
      have hN' : h ^ N = m := hN
      have hc' : m * cc * h ^ f ∉ z := by
        rw [← hN']
        intro hm'
        rcases hz.mem_or_mem hm' with h1 | h1
        · rcases hz.mem_or_mem h1 with h2 | h2
          · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.pow_not_mem hz hh N h2
          · exact hcc h2
        · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.pow_not_mem hz hh f h1
      refine ⟨⟨Ideal.Quotient.mk _ (m * cc * h ^ f), fun hm' => hc' ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.mk_mem_map_quotient_iff hPz _).1 hm')⟩, ?_⟩
      show Ideal.Quotient.mk _ (m * cc * h ^ f) * Ideal.Quotient.mk _ s1 =
        Ideal.Quotient.mk _ (m * cc * h ^ f) * Ideal.Quotient.mk _ s2
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton']
      exact ⟨m * tt * h ^ e, by linear_combination -hm⟩
  refine ⟨(IsLocalization.algEquiv z1.primeCompl (Localization.AtPrime z1) (Localization.AtPrime z2)).toRingEquiv,
    fun s => ?_⟩
  exact (IsLocalization.algEquiv z1.primeCompl (Localization.AtPrime z1) (Localization.AtPrime z2)).commutes
    (Ideal.Quotient.mk _ s)
end

section

variable {S' : Type u} [CommRing S'] {h : S'} {P : S'} {P2 : Localization.Away h}
  (hP : algebraMap S' (Localization.Away h) P = P2) {z : Ideal S'} (hz : z.IsPrime) (hh : h ∉ z) (hPz : P ∈ z)

include hP hz hh hPz in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isRegularLocalRing_localizationAway_quotient [hzb : (z.map (Ideal.Quotient.mk (Ideal.span {P}))).IsPrime]
    [hzb2 : ((z.map (algebraMap S' (Localization.Away h))).map (Ideal.Quotient.mk (Ideal.span {P2}))).IsPrime]
    {s : ℕ} (x : Fin s → S') (hreg : IsRegularLocalRing (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {P})))))
    (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i => algebraMap _ (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {P}))))
      (Ideal.Quotient.mk (Ideal.span {P}) (x i)))) :
    IsRegularLocalRing (Localization.AtPrime ((z.map (algebraMap S' (Localization.Away h))).map
        (Ideal.Quotient.mk (Ideal.span {P2})))) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun i => algebraMap _ (Localization.AtPrime ((z.map (algebraMap S' (Localization.Away h))).map
        (Ideal.Quotient.mk (Ideal.span {P2})))) (Ideal.Quotient.mk (Ideal.span {P2}) (algebraMap S' _ (x i)))) := by
  obtain ⟨E, hE⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.exists_ringEquiv_localizationAtPrime_quotient hP hz hh hPz
  refine ⟨IsRegularLocalRing.of_ringEquiv E, ?_⟩
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogChartLocalizationAway.isPartOfRegularSystemOfParameters_map_ringEquiv E hx
  simp only [hE] at this
  exact this
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.RegularParametersLocalizationAwaySupplement
