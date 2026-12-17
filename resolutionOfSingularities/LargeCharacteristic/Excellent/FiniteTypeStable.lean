import LargeCharacteristic.Excellent.GRingPolynomial

noncomputable section

universe u

namespace LargeCharacteristic

namespace Excellent

theorem finiteTypeStable_comap_le_iff {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (N : Submonoid A) [IsLocalization N B] (p q : PrimeSpectrum B) :
    PrimeSpectrum.comap (algebraMap A B) p ≤ PrimeSpectrum.comap (algebraMap A B) q ↔ p ≤ q := by
  rw [← PrimeSpectrum.asIdeal_le_asIdeal, ← PrimeSpectrum.asIdeal_le_asIdeal,
    PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
  refine ⟨fun hpq => ?_, fun hpq => Ideal.comap_mono hpq⟩
  have hp := IsLocalization.map_under N B p.asIdeal
  have hq := IsLocalization.map_under N B q.asIdeal
  calc p.asIdeal = Ideal.map (algebraMap A B) (Ideal.comap (algebraMap A B) p.asIdeal) := hp.symm
    _ ≤ Ideal.map (algebraMap A B) (Ideal.comap (algebraMap A B) q.asIdeal) := Ideal.map_mono hpq
    _ = q.asIdeal := hq

theorem finiteTypeStable_isCatenaryRing_of_isLocalization {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] (N : Submonoid A) [IsLocalization N B] (h : IsCatenaryRing A) :
    IsCatenaryRing B := by
  let f : PrimeSpectrum B ↪o PrimeSpectrum A :=
    OrderEmbedding.ofMapLEIff (PrimeSpectrum.comap (algebraMap A B))
      (finiteTypeStable_comap_le_iff N)
  have hconn : (Set.range f).OrdConnected := by
    refine ⟨fun x _ y hy z hz => ?_⟩
    have hy' : y ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) := hy
    change z ∈ Set.range (PrimeSpectrum.comap (algebraMap A B))
    rw [PrimeSpectrum.localization_comap_range B N] at hy' ⊢
    exact Set.disjoint_of_subset_right (show (z.asIdeal : Set A) ⊆ y.asIdeal from hz.2) hy'
  intro s t hh hl hs ht
  have key := h (s.map f f.strictMono) (t.map f f.strictMono)
    (by simp only [LTSeries.head_map, hh]) (by simp only [LTSeries.last_map, hl])
    (fun i => (hs i).image f hconn) (fun i => (ht i).image f hconn)
  simpa using key

theorem finiteTypeStable_isOpen_regular_of_isLocalization {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] (N : Submonoid A) [IsLocalization N B]
    (h : IsOpen {z : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime z.asIdeal)}) :
    IsOpen {z : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime z.asIdeal)} := by
  have hset : {z : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime z.asIdeal)} =
      PrimeSpectrum.comap (algebraMap A B) ⁻¹'
        {z : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime z.asIdeal)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, PrimeSpectrum.comap_asIdeal]
    have : IsLocalization.AtPrime (Localization.AtPrime z.asIdeal)
        (z.asIdeal.comap (algebraMap A B)) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := N)
        (T := Localization.AtPrime z.asIdeal) z.asIdeal
    let e := IsLocalization.algEquiv (z.asIdeal.comap (algebraMap A B)).primeCompl
      (Localization.AtPrime (z.asIdeal.comap (algebraMap A B))) (Localization.AtPrime z.asIdeal)
    exact ⟨fun hz => @IsRegularLocalRing.of_ringEquiv _ _ hz _ _ e.symm.toRingEquiv,
      fun hz => @IsRegularLocalRing.of_ringEquiv _ _ hz _ _ e.toRingEquiv⟩
  rw [hset]
  exact h.preimage (PrimeSpectrum.continuous_comap _)

theorem finiteTypeStable_jTwo {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (h : IsJTwoRing R) : IsJTwoRing S := by
  intro B _ _ _
  let _ : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType R B := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  exact h B

theorem finiteTypeStable_universallyCatenary {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (h : IsUniversallyCatenaryRing R) :
    IsUniversallyCatenaryRing S := by
  intro B _ _ _
  let _ : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType R B := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
  exact h B

theorem finiteTypeStable_jTwo_localization {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization M S]
    (h : IsJTwoRing R) : IsJTwoRing S := by
  intro B _ _ _
  let _ : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.of_isLocalization S M
  have : Algebra.EssFiniteType R B := Algebra.EssFiniteType.comp R S B
  exact finiteTypeStable_isOpen_regular_of_isLocalization (Algebra.EssFiniteType.submonoid R B)
    (h _)

theorem finiteTypeStable_universallyCatenary_localization {R : Type u} [CommRing R]
    [IsNoetherianRing R] (M : Submonoid R) (S : Type u) [CommRing S] [Algebra R S]
    [IsLocalization M S] (h : IsUniversallyCatenaryRing R) : IsUniversallyCatenaryRing S := by
  intro B _ _ _
  let _ : Algebra R B := ((algebraMap S B).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.of_isLocalization S M
  have : Algebra.EssFiniteType R B := Algebra.EssFiniteType.comp R S B
  exact finiteTypeStable_isCatenaryRing_of_isLocalization (Algebra.EssFiniteType.submonoid R B)
    (h _)

theorem isExcellentRing_of_finiteType {p : ℕ} [Fact p.Prime] {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (hp : (p : R) = 0)
    (h : IsExcellentRing R) : IsExcellentRing S := by
  have := h.1
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType R S)
  refine ⟨Algebra.FiniteType.isNoetherianRing R S, ?_, finiteTypeStable_jTwo h.2.2.1,
    finiteTypeStable_universallyCatenary h.2.2.2⟩
  exact gRingStable_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)
    (gRingStable_quotient _ (gRingStable_mvPolynomial hp h.2.1 n))

theorem isExcellentRing_localization {R : Type u} [CommRing R] (M : Submonoid R) (S : Type u)
    [CommRing S] [Algebra R S] [IsLocalization M S] (h : IsExcellentRing R) :
    IsExcellentRing S := by
  have := h.1
  exact ⟨IsLocalization.isNoetherianRing M S h.1, gRingStable_localization M S h.2.1,
    finiteTypeStable_jTwo_localization M S h.2.2.1,
    finiteTypeStable_universallyCatenary_localization M S h.2.2.2⟩

end Excellent

end LargeCharacteristic

end

