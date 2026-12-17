import Foliation.Curves.GaloisCharts.PiecesGaloisChartsResolution
import Foliation.Curves.GlobalStep.LcLocusClosed
import Foliation.Curves.GlobalStep.DivisorValuationFacts
import Foliation.Compat.Algebra.SubalgebraSpectrum

namespace Foliation.Curves.GaloisCharts

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem awaySubalgebra_eq_away (B : Subalgebra k K) (h : K) : awaySubalgebra k B h = away B h := by
  unfold awaySubalgebra away
  rw [Set.insert_eq, Set.union_comm]

theorem isLocalRingOfPiece_iff_mem_spec' (A O : Subalgebra k K) : IsLocalRingOfPiece k A O ↔ O ∈ spec A := by
  constructor
  · rintro ⟨P, hP, h⟩
    exact ⟨P, hP, SetLike.coe_injective (h.trans (localizationSet_eq_localizationAt hP))⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, hP, (localizationSet_eq_localizationAt hP).symm⟩

theorem isChart_of_isNormalModel {s : ℕ} {A : Fin s → Subalgebra k K} (hM : IsModelData k A)
    (hn : IsNormalModel k A) (j : Fin s) : IsAffineChart (A j) := by
  have hb := subalgebraSpectrumProperties k
  obtain ⟨hfg, hfr⟩ := hM.2 j
  refine ⟨hfg, hfr, fun x hx => ?_⟩
  refine hb.mem_local.2 fun R hR => ?_
  have hle : A j ≤ R := Localizations.le_of_mem_spec hR
  have hRm : IsLocalRingOfModel k A R := (isLocalRingOfModel_iff_mem_spec A R).2 ⟨j, hR⟩
  have : IsIntegrallyClosed R := hn R hRm
  have hfrR : SpansFractionField R := fun z => by
    obtain ⟨a, ha, b, hb', h0, rfl⟩ := hfr z
    exact ⟨a, hle ha, b, hle hb', h0, rfl⟩
  have : IsFractionRing R K := Localizations.isFractionRing_of_spansFractionField hfrR
  have hxR : IsIntegral R x :=
    hb.normal_val.2 fun O hO hRO => hb.normal_val.1 hx O hO (hle.trans hRO)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxR
  rw [← hy]; exact y.2

theorem localizationAt_le_localizationAt_of_le {B : Subalgebra k K} {p q : Ideal B} (hpq : p ≤ q) : localizationAt B q ≤ localizationAt B p := by
  unfold localizationAt
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · exact Algebra.subset_adjoin (Or.inr ⟨b, fun h => hb (hpq h), rfl⟩)

theorem val_eq_zero_of_isUnitIn {ν : AddValuation K (WithTop ℤ)} {E : Subalgebra k K}
    (hν : IsNormalizedValuationOf ν (E : Set K)) {x : K} (hx : IsUnitIn E x) : ν x = 0 := by
  obtain ⟨h1, h0, h2⟩ := hx
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν h0
  have e1 := (mem_iff_val_nonneg hν x).1 h1
  have e2 := (mem_iff_val_nonneg hν _).1 h2
  rw [ha] at e1; rw [val_inv_eq_neg_intCast ν ha] at e2
  have : (0 : ℤ) ≤ a := by exact_mod_cast e1
  have : (0 : ℤ) ≤ -a := by exact_mod_cast e2
  rw [ha]; exact_mod_cast (by omega : a = 0)

theorem mem_minimalPrimes_span_of_normalisedVal {B : Subalgebra k K} {p : Ideal B} (hp : p.IsPrime)
    {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν ((localizationAt B p : Subalgebra k K) : Set K))
    {t : B} (ht0 : (t : K) ≠ 0) (htp : t ∈ p) : p ∈ (Ideal.span {t}).minimalPrimes := by
  refine ⟨⟨hp, (Ideal.span_singleton_le_iff_mem _).2 htp⟩, ?_⟩
  rintro q ⟨hq, htq⟩ hqp y hy
  have htq' : t ∈ q := (Ideal.span_singleton_le_iff_mem _).1 htq
  by_cases hy0 : (y : K) = 0
  · rw [show y = 0 from Subtype.ext hy0]; exact q.zero_mem
  obtain ⟨r, hr⟩ := exists_int_val_eq_of_ne_zero ν hy0
  obtain ⟨s, hs⟩ := exists_int_val_eq_of_ne_zero ν ht0

  have hyE : (y : K) ∈ (localizationAt B p : Subalgebra k K) := Localizations.le_of_mem_spec ⟨p, hp, rfl⟩ y.2
  have hr0 : (0 : ℤ) ≤ r := by
    have := (mem_iff_val_nonneg hν _).1 hyE; rw [hr] at this; exact_mod_cast this
  have hr1 : (1 : ℤ) ≤ r := by
    by_contra hlt
    have hr00 : r = 0 := by omega
    apply AwaySubalgebras.not_isUnitIn_localizationAt_of_mem hp hy
    refine ⟨hyE, hy0, ?_⟩
    rw [← SetLike.mem_coe, mem_iff_val_nonneg hν, val_inv_eq_neg_intCast ν hr, hr00]; simp
  set n := s.toNat with hn
  have hns : s ≤ (n : ℤ) := Int.self_le_toNat s
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have hu : (y : K) ^ n * (t : K)⁻¹ ∈ (localizationAt B p : Subalgebra k K) := by
    rw [← SetLike.mem_coe, mem_iff_val_nonneg hν, AddValuation.map_mul, AddValuation.map_pow, hr,
      val_inv_eq_neg_intCast ν hs, nsmul_intCast_eq_mul]
    have : (0 : ℤ) ≤ (n : ℤ) * r + -s := by nlinarith
    exact_mod_cast this
  obtain ⟨c, d, hd, e⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hp).1 hu
  have hd0 : (d : K) ≠ 0 := fun h => hd (by rw [show d = 0 from Subtype.ext h]; exact p.zero_mem)
  have key : y ^ n * d = c * t := by
    apply Subtype.ext
    push_cast
    field_simp at e
    linear_combination e
  have hmem : y ^ n * d ∈ q := by rw [key]; exact q.mul_mem_left c htq'
  rcases hq.mem_or_mem hmem with h | h
  · exact hq.mem_of_pow_mem n h
  · exact absurd (hqp h) hd

end Foliation.Curves.GaloisCharts
