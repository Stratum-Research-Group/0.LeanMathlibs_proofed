import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonUnitsSpan
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.CotangentIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.RegularParameterOpenness
universe u

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen

theorem regularSystemOfParametersOpen_of_regularLocusIsOpen (k : Type u) [CommRing k] [IsNoetherianRing k] (h : Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.RegularLocusIsOpenOfFiniteTypeAlgebra k) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularSystemOfParametersOpen k := by
  classical
  intro K _ _ _ A R r c x y hA hR hxR hx0 hyR hmax hdim
  obtain ⟨q, hq, hRq⟩ := hR
  choose a b hb hab using fun i => (mem_localizationAt hq).1 (hRq ▸ hxR i)
  set sA : A := ∏ i, b i with hsA
  have hsAq : sA ∉ q := fun h => by
    obtain ⟨i, -, hi⟩ := (hq.prod_mem_iff).1 h
    exact hb i hi
  set s₀ : K := (sA : K) with hs₀
  have hs₀A : s₀ ∈ A := sA.2
  have hs₀U : IsUnitIn R s₀ := hRq ▸ isUnitIn_localizationAt hsAq
  have hs₀0 : s₀ ≠ 0 := hs₀U.2.1
  obtain ⟨hCc, hCs⟩ := AwayLocalization.isNormalAffineChart_away hA hs₀A hs₀0
  have hxC : ∀ i, x i ∈ away A s₀ := by
    intro i
    rw [AwayLocalization.mem_away_iff hs₀A hs₀0]
    refine ⟨1, ?_⟩
    have e : s₀ ^ 1 * x i = (a i : K) * ((∏ j ∈ Finset.univ.erase i, b j : A) : K) := by
      rw [hab i, pow_one, hs₀, hsA, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i)]
      have := coe_ne_zero_of_not_mem (hb i)
      push_cast
      field_simp
    rw [e]
    exact mul_mem (a i).2 (Subtype.mem _)
  have hRC : R ∈ spec (away A s₀) := by
    rw [hCs]
    exact ⟨⟨q, hq, hRq⟩, hs₀U⟩
  have hCR := NormalAffineChart.le_of_mem_spec hRC
  obtain ⟨P, hP, hPiff, -, hPloc⟩ := NormalAffineChart.exists_isPrime_eq_localizationAt_of_mem_spec hCR hRC
  let algR : Algebra (away A s₀) R := (Subalgebra.inclusion hCR).toRingHom.toAlgebra
  have := hPloc
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R P
  have hCft : Algebra.FiniteType k (away A s₀) := (Subalgebra.fg_iff_finiteType _).1 hCc.1
  have hCN : IsNoetherianRing (away A s₀) := Algebra.FiniteType.isNoetherianRing k _
  have : IsNoetherianRing R := IsLocalization.isNoetherianRing P.primeCompl R hCN
  let z : Fin r → away A s₀ := fun i => ⟨x i, hxC i⟩
  let w : Fin c → R := fun j => ⟨y j, hyR j⟩
  have hm : maximalIdeal R = Ideal.span (Set.range (algebraMap (away A s₀) R ∘ z) ∪ Set.range w) := by
    rw [← RegularLocusOpen.nonUnitsIn_eq_spanIn_iff, hmax, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  have hzP : ∀ i, z i ∈ P := fun i => (hPiff (z i)).2 (by
    have : x i ∈ nonUnitsIn R := by
      rw [hmax]
      exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    exact this.2)
  have hL : ∀ T : Finset (Fin r), IsRegularLocalRing (R ⧸ (spanImage z T).map (algebraMap (away A s₀) R)) ∧
      ∀ j ∉ T, ¬ MemLocalizedIdeal P (spanImage z T) (z j) := by
    intro T
    obtain ⟨h1, h2⟩ := isRegularLocalRing_quotient_spanImage_of_maximalIdeal_eq (algebraMap (away A s₀) R ∘ z) w hm hdim T
    rw [spanImage_comp] at h1 h2
    refine ⟨h1, fun j hj hs => h2 j hj ?_⟩
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (algebraMap_mem_map_iff_memLocalizedIdeal (L := R) P _ _).2 hs
  have hO : ∀ I : Ideal (away A s₀),
      IsOpen {P : PrimeSpectrum (away A s₀ ⧸ I) | IsRegularLocalRing (Localization.AtPrime P.asIdeal)} := by
    intro I
    have : Algebra.FiniteType k (away A s₀ ⧸ I) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ_surjective k I)
    exact h (away A s₀ ⧸ I)
  obtain ⟨t, htP, ht⟩ := exists_notMem_isRegularLocalRing_quotient_spanImage hO z P hzP R hL
  have htU : IsUnitIn R (t : K) := by
    by_contra h
    exact htP ((hPiff t).2 h)
  obtain ⟨n, hn⟩ := (AwayLocalization.mem_away_iff hs₀A hs₀0).1 t.2
  have ht₀U : IsUnitIn R (s₀ ^ n * t) := NormalAffineChart.IsUnitIn.mul (isUnitIn_pow hs₀U n) htU
  have ht₀0 : s₀ ^ n * (t : K) ≠ 0 := ht₀U.2.1
  refine ⟨s₀ * (s₀ ^ n * t), mul_mem hs₀A hn, NormalAffineChart.IsUnitIn.mul hs₀U ht₀U, fun i => ?_, ?_⟩
  · have hle : away A s₀ ≤ away A (s₀ * (s₀ ^ n * t)) := by
      refine AwayLocalization.away_le (AwayLocalization.le_away A _) ?_
      have htne : (t : K) ≠ 0 := htU.2.1
      have e : s₀⁻¹ = (s₀ ^ n * t) * (s₀ * (s₀ ^ n * t))⁻¹ := by
        field_simp
      rw [e]
      exact mul_mem (AwayLocalization.le_away A _ hn) (AwayLocalization.inv_mem_away A _)
    exact hle (hxC i)
  · intro R' hR'
    have hsne : s₀ * (s₀ ^ n * t) ≠ 0 := (NormalAffineChart.IsUnitIn.mul hs₀U ht₀U).2.1
    obtain ⟨-, hspec⟩ := AwayLocalization.isNormalAffineChart_away hA (mul_mem hs₀A hn) hsne
    rw [hspec] at hR'
    obtain ⟨hR'A, hU⟩ := hR'
    have hAR' := NormalAffineChart.le_of_mem_spec hR'A
    have hs₀U' : IsUnitIn R' s₀ := NormalAffineChart.IsUnitIn.of_mul_left hU (hAR' hs₀A) (hAR' hn)
    have ht₀U' : IsUnitIn R' (s₀ ^ n * t) :=
      NormalAffineChart.IsUnitIn.of_mul_left (by rw [mul_comm]; exact hU) (hAR' hn) (hAR' hs₀A)
    have hR'C : R' ∈ spec (away A s₀) := by
      rw [hCs]
      exact ⟨hR'A, hs₀U'⟩
    have hCR' := NormalAffineChart.le_of_mem_spec hR'C
    have htU' : IsUnitIn R' (t : K) := by
      have e : (t : K) = (s₀ ^ n * t) * (s₀ ^ n)⁻¹ := by
        field_simp [pow_ne_zero n hs₀0]
      rw [e]
      exact NormalAffineChart.IsUnitIn.mul ht₀U' (NormalAffineChart.IsUnitIn.inv (isUnitIn_pow hs₀U' n))
    obtain ⟨Q, hQ, hQiff, -, hQloc⟩ := NormalAffineChart.exists_isPrime_eq_localizationAt_of_mem_spec hCR' hR'C
    let algR' : Algebra (away A s₀) R' := (Subalgebra.inclusion hCR').toRingHom.toAlgebra
    have := hQloc
    have : IsLocalRing R' := IsLocalization.AtPrime.isLocalRing R' Q
    have htQ : t ∉ Q := fun h => (hQiff t).1 h htU'
    set T : Finset (Fin r) := Finset.univ.filter (fun i => z i ∈ Q) with hT
    have hTQ : ∀ i ∈ T, z i ∈ Q := fun i hi => (Finset.mem_filter.1 hi).2
    obtain ⟨hregT, hch⟩ := ht Q hQ htQ T hTQ
    have hker : spanImage z T ≤ Q := spanImage_le z T Q hTQ
    have hQb : (Q.map (Ideal.Quotient.mk (spanImage z T))).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hker)
    have hcomap : (Q.map (Ideal.Quotient.mk (spanImage z T))).comap (Ideal.Quotient.mk (spanImage z T)) = Q := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker]
      exact sup_eq_left.2 hker
    have hreg' := (isRegularLocalRing_quotient_map_iff_localization (L := R') Q (spanImage z T) _ hcomap).2 (hregT _ hcomap)
    obtain ⟨c', y', hm', hd'⟩ := exists_maximalIdeal_localization_eq_span_union (L := R') Q z T hTQ hreg' hch
    have hTset : {i | x i ∈ nonUnitsIn R'} = (T : Set (Fin r)) := by
      ext i
      simp only [Set.mem_setOf_eq, hT, Finset.coe_filter, Finset.mem_univ, true_and]
      rw [hQiff]
      exact ⟨fun h => h.2, fun h => ⟨hCR' (hxC i), h⟩⟩
    refine ⟨c', fun j => (y' j : K), fun j => (y' j).2, ?_, ?_⟩
    · have e : x '' {i | x i ∈ nonUnitsIn R'} ∪ Set.range (fun j => (y' j : K)) =
          Subtype.val '' ((algebraMap (away A s₀) R' ∘ z) '' (T : Set (Fin r)) ∪ Set.range y') := by
        rw [hTset, Set.image_union, Set.image_image, ← Set.range_comp]
        rfl
      rw [e, RegularLocusOpen.nonUnitsIn_eq_spanIn_iff]
      exact hm'
    · have hc : Nat.card {i // x i ∈ nonUnitsIn R'} = T.card := by
        have e : Nat.card {i // x i ∈ nonUnitsIn R'} = Nat.card ({i | x i ∈ nonUnitsIn R'} : Set (Fin r)) := rfl
        rw [e, hTset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      rw [hc]
      exact hd'

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.RegularParameterOpenness
