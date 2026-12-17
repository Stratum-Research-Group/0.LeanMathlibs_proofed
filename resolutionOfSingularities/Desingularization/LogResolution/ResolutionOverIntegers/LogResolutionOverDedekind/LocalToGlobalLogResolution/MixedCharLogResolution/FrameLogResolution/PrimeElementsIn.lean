import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LocalizationAtUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrimeElementLocalization

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem spanIn_subset_radicalIn_of_forall_prime {S : Subalgebra k K} {G : Set K} (hG : G ⊆ S) {x : K} (hxS : x ∈ S)
    (h : ∀ P : Ideal S, P.IsPrime → (⟨x, hxS⟩ : S) ∈ P → ∀ f (hf : f ∈ G), (⟨f, hG hf⟩ : S) ∈ P) :
    spanIn S G ⊆ radicalIn S {x} := by
  intro f hf
  have hfS : f ∈ S := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.spanIn_subset hG hf
  refine ⟨hfS, ?_⟩
  have hrad : (⟨f, hfS⟩ : S) ∈ (Ideal.span {(⟨x, hxS⟩ : S)}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hle, hP⟩
    have hxP : (⟨x, hxS⟩ : S) ∈ P := hle (Ideal.subset_span rfl)
    have key : Submodule.span S G ≤ P.map (Algebra.linearMap S K) := by
      rw [Submodule.span_le]
      intro g hg
      exact ⟨⟨g, hG hg⟩, h P hP hxP g hg, rfl⟩
    obtain ⟨z, hz, hze⟩ := key hf
    have e : z = ⟨f, hfS⟩ := Subtype.ext hze
    rwa [← e]
  obtain ⟨n, hn⟩ := hrad
  refine ⟨n, mem_spanIn_singleton_iff.2 ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨r, r.2, ?_⟩
  have := congrArg Subtype.val hr
  simpa using this.symm

theorem exists_isPrimeElementIn_mem_nonUnitsIn {R O : Subalgebra k K} (hpt : IsChartPoint R) [IsRegularLocalRing R] (hRO : R ≤ O)
    (hval : IsValuationSubalgebra O) (hnt : ∃ y : K, y ∉ O) :
    ∃ x, x ∈ R ∧ x ≠ 0 ∧ x ∈ nonUnitsIn O ∧ IsPrimeElementIn R x ∧ x ∈ nonUnitsIn R := by
  have hB := chartAxioms_of_isNoetherianRing k
  have : IsLocalRing O := hB.loc_iff.1 (hB.val hval).1
  obtain ⟨hdom, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing R
  have := hdom
  have : UniqueFactorizationMonoid R := hufd
  let f : R →+* O := (Subalgebra.inclusion hRO).toRingHom
  let P : Ideal R := (IsLocalRing.maximalIdeal O).comap f
  have hPp : P.IsPrime := Ideal.comap_isPrime f _
  have memP : ∀ z : R, z ∈ P ↔ (z : K) ∈ nonUnitsIn O := by
    intro z
    show f z ∈ IsLocalRing.maximalIdeal O ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
    exact ⟨fun h => ⟨hRO z.2, h⟩, fun h => h.2⟩
  have hne : P ≠ ⊥ := by
    obtain ⟨y, hy⟩ := hnt
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hB.pt hpt).2.2.1 y
    intro hbot
    have hbP : (⟨b, hb⟩ : R) ∈ P := by
      rw [memP]; refine ⟨hRO hb, fun hu => hy ?_⟩
      rw [div_eq_mul_inv]; exact O.mul_mem (hRO ha) hu.2.2
    rw [hbot, Ideal.mem_bot] at hbP
    exact hb0 (congrArg Subtype.val hbP)
  obtain ⟨x', hxP, hpr⟩ := hPp.exists_mem_prime_of_ne_bot hne
  refine ⟨x', x'.2, fun h => hpr.ne_zero (Subtype.ext h), (memP x').1 hxP, ?_,
    ⟨x'.2, fun hu => hpr.not_isUnit ((hB.isU_iff x').1 hu)⟩⟩
  intro a b ha hb hab
  obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 hab
  have hdvd : x' ∣ (⟨a, ha⟩ : R) * ⟨b, hb⟩ := ⟨⟨r, hr⟩, Subtype.ext (by simp [e, mul_comm])⟩
  rcases hpr.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    refine mem_spanIn_singleton_iff.2 ⟨c, c.2, ?_⟩
    have := congrArg Subtype.val hc
    simpa [mul_comm] using this
  · right
    refine mem_spanIn_singleton_iff.2 ⟨c, c.2, ?_⟩
    have := congrArg Subtype.val hc
    simpa [mul_comm] using this

theorem exists_nonUnitsIn_inter_eq_spanIn_singleton {W : PointSpace k K} (hWv : IsNormalVariety W) {R O : Subalgebra k K} (hR : R ∈ W) (hO : O ∈ W)
    (hval : IsValuationSubalgebra O) [IsNoetherianRing O] (hnt : ∃ y : K, y ∉ O) (hRO : R ≤ O) [IsRegularLocalRing R] :
    ∃ x, x ∈ R ∧ x ≠ 0 ∧ x ∈ nonUnitsIn O ∧ ∀ z, z ∈ R ∧ z ∈ nonUnitsIn O ↔ z ∈ spanIn R {x} := by
  obtain ⟨A, hA, hRA, hsub⟩ := exists_isNormalAffineChart_mem_spec hWv hR
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have hOA := mem_spec_of_isValuationSubalgebra hWv hsub hO hval (le_trans (le_of_mem_spec hRA) hRO)
  have hcen := exists_isUnitIn_mul_mem_of_mem_spec hOA (le_of_mem_spec hRA)
  obtain ⟨x, hxR, hx0, hxO, hpr, hxnu⟩ := exists_isPrimeElementIn_mem_nonUnitsIn hpt hRO hval hnt
  refine ⟨x, hxR, hx0, hxO, fun z => ⟨fun h => mem_spanIn_singleton_of_mem_nonUnitsIn hRO hval hcen hxO hx0 hpr hxnu h.1 h.2,
    fun hz => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hz
    exact R.mul_mem hr hxR
  · obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hz
    exact mul_mem_nonUnitsIn (hRO hr) hxO

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrimeElementLocalization
