import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
namespace Desingularization.FunctorialResolution.ChartRegularity.ChartMaps
universe u

section

open IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.map_chart_eq_span {A : Type u} [CommRing A] (𝔞 : Ideal A) (f : A) (hf : f ∈ 𝔞) :
    𝔞.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)) =
      Ideal.span {algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f) f} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, Ideal.mem_span_singleton']
    have hmem : algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g *
        IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f) ∈
        _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f := by
      have hx : algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g *
          IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f) ∈ Algebra.adjoin A
            {x | ∃ g ∈ 𝔞, x = algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g *
              IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)} :=
        Algebra.subset_adjoin ⟨g, hg, rfl⟩
      show _ ∈ integralClosure _ _
      exact Subalgebra.algebraMap_mem (integralClosure _ _) (⟨_, hx⟩ : ↥(Algebra.adjoin A _))
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    show _ * algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) f =
      algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g
    rw [mul_assoc, IsScalarTower.algebraMap_apply A (FractionRing A)
      (Localization.Away (algebraMap A (FractionRing A) f)) f,
      mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, mul_one]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hf

theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.mem_closed_iff_vanishingIdeal_le {S : Type u} [CommRing S] (Z : Set (PrimeSpectrum S)) (hZ : IsClosed Z)
    (P : PrimeSpectrum S) : P ∈ Z ↔ PrimeSpectrum.vanishingIdeal Z ≤ P.asIdeal := by
  have h := congrArg (P ∈ ·) (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Z)
  simp only [hZ.closure_eq] at h
  rw [← h, PrimeSpectrum.mem_zeroLocus]
  rfl

theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.map_vanishingIdeal_eq_span {S C : Type u} [CommRing S] [CommRing C] [Algebra S C] (Q : Ideal S) [Q.IsPrime]
    [IsLocalization.AtPrime C Q] (Z : Set (PrimeSpectrum S)) (hZ : IsClosed Z) (s : S)
    (hs : (Ideal.span {algebraMap S C s}).IsPrime)
    (H : ∀ P : PrimeSpectrum S, P.asIdeal ≤ Q → (P ∈ Z ↔ s ∈ P.asIdeal)) :
    (PrimeSpectrum.vanishingIdeal Z).map (algebraMap S C) = Ideal.span {algebraMap S C s} := by
  have h1 : (PrimeSpectrum.vanishingIdeal Z).map (algebraMap S C) =
      ((PrimeSpectrum.vanishingIdeal Z).map (algebraMap S C)).radical := by
    rw [← IsLocalization.map_radical Q.primeCompl C, (PrimeSpectrum.isRadical_vanishingIdeal Z).radical]
  rw [h1, ← hs.radical, Ideal.radical_eq_sInf, Ideal.radical_eq_sInf]
  congr 1
  ext J
  simp only [Set.mem_ofPred_eq]
  refine and_congr_left fun hJ => ?_
  have hd := ((IsLocalization.isPrime_iff_isPrime_disjoint Q.primeCompl C J).1 hJ).2
  have hle : J.comap (algebraMap S C) ≤ Q := by
    intro x hx
    by_contra hxQ
    exact Set.disjoint_left.1 hd (show x ∈ Q.primeCompl from hxQ) hx
  rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, ← Ideal.mem_comap]
  have : (J.comap (algebraMap S C)).IsPrime := Ideal.comap_isPrime _ _
  rw [← H ⟨J.comap (algebraMap S C), inferInstance⟩ hle, _root_.Desingularization.FunctorialResolution.ChartRegularity.mem_closed_iff_vanishingIdeal_le Z hZ]

theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.map_vanishingIdeal_eq_top_of_not_mem {S C : Type u} [CommRing S] [CommRing C] [Algebra S C] (Q : Ideal S) [Q.IsPrime]
    [IsLocalization.AtPrime C Q] (Z : Set (PrimeSpectrum S)) (hZ : IsClosed Z)
    (hQ : (⟨Q, inferInstance⟩ : PrimeSpectrum S) ∉ Z) :
    (PrimeSpectrum.vanishingIdeal Z).map (algebraMap S C) = ⊤ := by
  rw [_root_.Desingularization.FunctorialResolution.ChartRegularity.mem_closed_iff_vanishingIdeal_le Z hZ] at hQ
  obtain ⟨v, hv, hvQ⟩ := SetLike.not_le_iff_exists.1 hQ
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hv)
    ((IsLocalization.AtPrime.isUnit_to_map_iff C Q v).2 hvQ)

theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.span_range_ringEquiv_eq_maximalIdeal {R C : Type u} [CommRing R] [CommRing C] [IsLocalRing R] [IsLocalRing C] (E : R ≃+* C)
    {m : ℕ} (z : Fin m → R) (hz : Ideal.span (Set.range z) = maximalIdeal R) :
    Ideal.span (Set.range fun i => E (z i)) = maximalIdeal C := by
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal E, ← hz, Ideal.map_span, ← Set.range_comp]
  rfl

theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.isMonomialRegular_of_regularSystem {A C : Type u} [CommRing A] [CommRing C] [IsLocalRing C] [Algebra A C] {r : ℕ}
    (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (hreg : IsRegularLocalRing C) (a : C) (m : ℕ) (z : Fin m → C)
    (hz : Ideal.span (Set.range z) = maximalIdeal C) (hdim : ringKrullDim C = m)
    (ha : 𝔞.map (algebraMap A C) = Ideal.span {a}) (inB : Fin r → Prop) (τ : ∀ D, inB D → Fin m)
    (hτ : ∀ D D' (h : inB D) (h' : inB D'), τ D h = τ D' h' → D = D')
    (hin : ∀ D (h : inB D), (𝔡 D).map (algebraMap A C) = Ideal.span {a} ^ d * Ideal.span {z (τ D h)})
    (hout : ∀ D, ¬ inB D → (𝔡 D).map (algebraMap A C) = Ideal.span {a} ^ d) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := C) 𝔞 𝔡 d := by
  classical
  let l : Fin r → C := fun D => if h : inB D then z (τ D h) else 1
  have hl : ∀ D, ¬ IsUnit (l D) → inB D := fun D hD => by
    by_contra h
    apply hD
    show IsUnit (if h : inB D then z (τ D h) else 1)
    rw [dif_neg h]
    exact isUnit_one
  refine ⟨hreg, a, l, m, z, ha, fun D => ?_, hz, hdim, fun D => τ D.1 (hl D.1 D.2), fun D D' hDD =>
    Subtype.ext (hτ _ _ _ _ hDD), fun D => ?_⟩
  · show _ = Ideal.span {a ^ d * (if h : inB D then z (τ D h) else 1)}
    by_cases h : inB D
    · rw [hin D h, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, dif_pos h]
    · rw [hout D h, Ideal.span_singleton_pow, dif_neg h, mul_one]
  · show Associated (if h : inB D.1 then z (τ D.1 h) else 1) _
    rw [dif_pos (hl D.1 D.2)]

end

end Desingularization.FunctorialResolution.ChartRegularity.ChartMaps
